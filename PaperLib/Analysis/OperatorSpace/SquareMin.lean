module

public import PaperLib.Analysis.OperatorSpace.MatrixRange.Convexity
public import PaperLib.Analysis.OperatorSpace.NumericalRadius
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.CStarAlgebra.Quasicentral
import PaperLib.Analysis.OperatorSpace.MatrixRange.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Minimal Noncommutative Square, Choi–Li Characterization, and Lifting

This module develops the minimal noncommutative square $\square^{\min}$ and its associated
$3$-dimensional operator system $\mathcal{O}_{w + iw} \subseteq \mathbb{C}^4$ under standard Lean
axioms: the exact Choi–Li (2001, Theorem 2.5) numerical-radius characterization, the lifting
property for every target $C^*$-algebra universe, the Li–Poon non-OMAX Pauli witness, and the
Passer–Shalit–Solel $\frac{1}{\sqrt{2}}$-scaling theorem.

## Main declarations

- `PaperLib.OperatorSpace.unitSquare`, `PaperLib.OperatorSpace.fourthRootsUnitary`,
  `PaperLib.OperatorSpace.squareMinGen`, `PaperLib.OperatorSpace.squareMinOpSys`,
  `PaperLib.OperatorSpace.mem_squareMinOpSys_iff`,
  `PaperLib.OperatorSpace.matrixRange_squareMinGen_eq_minMatrixConvex_unitSquare`.
- `PaperLib.OperatorSpace.mem_minMatrixConvex_unitSquare_iff_hasNumericalRadiusLeOne`: exact
  Choi–Li characterization via $\begin{pmatrix} 0 & a + b \\ a - b & 0 \end{pmatrix}$.
- `PaperLib.OperatorSpace.hasLiftingProperty_squareMinOpSys`: lifting property of
  $\mathcal{O}_{w + iw}$.
- `PaperLib.OperatorSpace.not_isOMAX_squareMinOpSys`: non-OMAX witness into
  $\mathrm{M}_2(\mathbb{C})$.
- `PaperLib.OperatorSpace.scaled_isUCPOn_squareMinOpSys_of_isUnitalPositiveOn`:
  $\frac{1}{\sqrt{2}}$-scaling.

## Source correspondence

- M.-D. Choi and C.-K. Li, *Constrained unitary dilations and numerical ranges*, J. Operator
  Theory **46** (2001), 435–447 (Theorem 2.5); B. Passer, O. M. Shalit, and B. Solel, J. Funct.
  Anal. **274** (2018), 3197–3253; C.-K. Li and Y.-T. Poon (2020).
-/

public section
noncomputable section

open Filter Set Topology
open CStarAlgebra
open scoped CStarAlgebra ComplexOrder Matrix

namespace PaperLib.OperatorSpace

/-! ### Section 1: Unit Square, Fourth-Roots Unitary, and $\mathcal{O}_{w + iw}$ -/

section SquareDefs

/-- The closed unit square $[-1, 1] \times [-1, 1]$ viewed as a subset of `Fin 1 → ℂ`. -/
@[expose] def unitSquare : Set (Fin 1 → ℂ) :=
  {z | |(z 0).re| ≤ 1 ∧ |(z 0).im| ≤ 1}

/-- Definitional unfolding of `PaperLib.OperatorSpace.unitSquare`. -/
theorem unitSquare_def : unitSquare = {z : Fin 1 → ℂ | |(z 0).re| ≤ 1 ∧ |(z 0).im| ≤ 1} := rfl

/-- Membership characterization for `PaperLib.OperatorSpace.unitSquare`. -/
@[simp, grind =] theorem mem_unitSquare_iff (z : Fin 1 → ℂ) :
    z ∈ unitSquare ↔ |(z 0).re| ≤ 1 ∧ |(z 0).im| ≤ 1 := Iff.rfl

/-- The diagonal unitary `w = ![1, I, -1, -I]` in `Fin 4 → ℂ` whose spectrum consists of the four
fourth roots of unity. -/
@[expose] def fourthRootsUnitary : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

/-- Definitional unfolding of `PaperLib.OperatorSpace.fourthRootsUnitary`. -/
theorem fourthRootsUnitary_def : fourthRootsUnitary = ![1, Complex.I, -1, -Complex.I] := rfl

/-- `fourthRootsUnitary` is a unitary element of `Fin 4 → ℂ`. -/
theorem fourthRootsUnitary_mem_unitary : fourthRootsUnitary ∈ unitary (Fin 4 → ℂ) := by
  rw [Unitary.mem_iff]
  constructor <;> (ext k; fin_cases k <;> simp [fourthRootsUnitary])

/-- `fourthRootsUnitary` satisfies `w ^ 4 = 1`. -/
@[simp] theorem fourthRootsUnitary_pow_four : fourthRootsUnitary ^ 4 = 1 := by
  ext k; fin_cases k
  · simp [fourthRootsUnitary]
  · simp [fourthRootsUnitary]
  · simp only [Fin.reduceFinMk, Pi.pow_apply, Pi.one_apply, fourthRootsUnitary,
      Matrix.cons_val]; norm_num
  · simp only [Fin.reduceFinMk, Pi.pow_apply, Pi.one_apply, fourthRootsUnitary,
      Matrix.cons_val]
    rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul]; simp

/-- The generator `(1 + I) • fourthRootsUnitary` of the minimal noncommutative square operator
system in `Fin 4 → ℂ`, taking the four vertex values `1 + I, -1 + I, -1 - I, 1 - I`. -/
@[expose] def squareMinGen : Fin 4 → ℂ := (1 + Complex.I) • fourthRootsUnitary

/-- Definitional unfolding of `PaperLib.OperatorSpace.squareMinGen`. -/
theorem squareMinGen_def : squareMinGen = (1 + Complex.I) • fourthRootsUnitary := rfl

/-- Coordinatewise evaluation of `PaperLib.OperatorSpace.squareMinGen`. -/
@[simp, grind =] theorem squareMinGen_apply (k : Fin 4) :
    squareMinGen k = (1 + Complex.I) * fourthRootsUnitary k := rfl

private lemma squareMinGen_vals :
    squareMinGen 0 = 1 + Complex.I ∧ squareMinGen 1 = -1 + Complex.I ∧
      squareMinGen 2 = -1 - Complex.I ∧ squareMinGen 3 = 1 - Complex.I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [squareMinGen_apply, fourthRootsUnitary, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; apply Complex.ext <;> simp)

private lemma star_squareMinGen_vals :
    star squareMinGen 0 = 1 - Complex.I ∧ star squareMinGen 1 = -1 - Complex.I ∧
      star squareMinGen 2 = -1 + Complex.I ∧ star squareMinGen 3 = 1 + Complex.I := by
  obtain ⟨h0, h1, h2, h3⟩ := squareMinGen_vals
  refine ⟨?_, ?_, ?_, ?_⟩
  · change star (squareMinGen 0) = _; rw [h0]; simp [sub_eq_add_neg]
  · change star (squareMinGen 1) = _; rw [h1]; simp [sub_eq_add_neg]
  · change star (squareMinGen 2) = _; rw [h2]; simp [sub_eq_add_neg]
  · change star (squareMinGen 3) = _; rw [h3]; simp [sub_eq_add_neg]

/-- The minimal noncommutative square operator system $\mathcal{O}_{w + iw} \subseteq \mathbb{C}^4$
generated by `squareMinGen`. -/
@[expose] def squareMinOpSys : Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.opSysOfTuple (fun _ : Fin 1 ↦ squareMinGen)

/-- Definitional unfolding of `PaperLib.OperatorSpace.squareMinOpSys`. -/
theorem squareMinOpSys_def :
    squareMinOpSys = Submodule.opSysOfTuple (fun _ : Fin 1 ↦ squareMinGen) := rfl

private def squareMinRealGen : Fin 4 → ℂ := ![1, -1, -1, 1]

private def squareMinImagGen : Fin 4 → ℂ := ![1, 1, -1, -1]

private lemma squareMinRealGen_eq :
    squareMinRealGen = (1 / 2 : ℂ) • (squareMinGen + star squareMinGen) := by
  ext k
  fin_cases k <;>
    (simp only [squareMinRealGen, Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul,
      squareMinGen_apply, fourthRootsUnitary, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.star_def, map_mul,
      map_add, map_one, map_neg, Complex.conj_I]; apply Complex.ext <;> simp; norm_num)

private lemma squareMinImagGen_eq :
    squareMinImagGen = (-(1 / 2 : ℂ) * Complex.I) • (squareMinGen - star squareMinGen) := by
  ext k
  fin_cases k <;>
    (simp only [squareMinImagGen, Pi.smul_apply, Pi.sub_apply, Pi.star_apply, smul_eq_mul,
      squareMinGen_apply, fourthRootsUnitary, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.star_def, map_mul,
      map_add, map_one, map_neg, Complex.conj_I]; apply Complex.ext <;> simp; norm_num)

private lemma squareMinRealGen_mem : squareMinRealGen ∈ squareMinOpSys := by
  rw [squareMinRealGen_eq]
  exact Submodule.smul_mem _ _ (add_mem (Submodule.apply_mem_opSysOfTuple _ 0)
    (Submodule.star_apply_mem_opSysOfTuple _ 0))

private lemma squareMinImagGen_mem : squareMinImagGen ∈ squareMinOpSys := by
  rw [squareMinImagGen_eq]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.apply_mem_opSysOfTuple _ 0)
    (Submodule.star_apply_mem_opSysOfTuple _ 0))

/-- Membership characterization for `PaperLib.OperatorSpace.squareMinOpSys`: a tuple `f : Fin 4 → ℂ`
lies in `squareMinOpSys` if and only if `f 0 + f 2 = f 1 + f 3`. -/
@[simp, grind =] theorem mem_squareMinOpSys_iff (f : Fin 4 → ℂ) :
    f ∈ squareMinOpSys ↔ f 0 + f 2 = f 1 + f 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := squareMinGen_vals
  obtain ⟨s0, s1, s2, s3⟩ := star_squareMinGen_vals
  refine ⟨fun hf ↦ ?_, fun hsum ↦ ?_⟩
  · rw [squareMinOpSys_def, Submodule.opSysOfTuple_def] at hf
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by simp; linear_combination hu + hv)
      (fun c _ _ hu ↦ by simp; linear_combination c * hu) hf
    rintro _ ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · simp
    · dsimp only; rw [h0, h1, h2, h3]; ring
    · dsimp only; rw [s0, s1, s2, s3]; ring
  · have hdecomp : f = ((f 0 + f 2) / 2) • (1 : Fin 4 → ℂ) +
        ((f 0 - f 1) / 2) • squareMinRealGen + ((f 1 - f 2) / 2) • squareMinImagGen := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, squareMinRealGen,
        squareMinImagGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · ring
      · ring
      · ring
      · linear_combination -hsum
    rw [hdecomp]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.one_mem_opSysOfTuple _))
      (Submodule.smul_mem _ _ squareMinRealGen_mem))
      (Submodule.smul_mem _ _ squareMinImagGen_mem)

private def cpOfFourPosAmbient {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (K : Fin 4 → B) (hK : ∀ k : Fin 4, 0 ≤ K k) : (Fin 4 → ℂ) →CP B where
  toLinearMap :=
    { toFun := fun f ↦ ∑ k : Fin 4, f k • K k
      map_add' := fun f g ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  map_cstarMatrix_nonneg' := fun r M hM ↦ by
    let ev (k : Fin 4) : (Fin 4 → ℂ) →⋆ₙₐ[ℂ] ℂ :=
      { toFun := fun f ↦ f k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
    have hdec : M.map (fun f ↦ ∑ k : Fin 4, f k • K k) =
        ∑ k : Fin 4, (M.map (ev k)).map (fun z : ℂ ↦ z • K k) := by
      ext p q; simp [CStarMatrix.sum_apply, ev]
    change 0 ≤ M.map (fun f ↦ ∑ k : Fin 4, f k • K k)
    rw [hdec]
    refine Finset.sum_nonneg fun k _ ↦ Submodule.cstarMatrix_smul_nonneg ?_ (hK k)
    let evk : CStarMatrix (Fin r) (Fin r) (Fin 4 → ℂ) →⋆ₙₐ[ℂ] CStarMatrix (Fin r) (Fin r) ℂ :=
      { toFun := fun X ↦ X.map (ev k)
        map_zero' := by ext p q; simp
        map_add' := fun _ _ ↦ by ext p q; simp
        map_smul' := fun _ _ ↦ by ext p q; simp
        map_mul' := fun _ _ ↦ by ext p q; simp [CStarMatrix.mul_apply, map_sum, map_mul]
        map_star' := fun _ ↦ by ext p q; simp [CStarMatrix.star_apply, map_star] }
    exact map_nonneg evk hM

/-- Every matrix-range level of `squareMinGen` coincides with the minimal matrix-convex set over
`unitSquare`: `matrixRange (fun _ : Fin 1 ↦ squareMinGen) = minMatrixConvex unitSquare`. -/
theorem matrixRange_squareMinGen_eq_minMatrixConvex_unitSquare :
    matrixRange (fun _ : Fin 1 ↦ squareMinGen) = minMatrixConvex unitSquare := by
  obtain ⟨g0, g1, g2, g3⟩ := squareMinGen_vals
  funext n
  ext a
  rw [mem_matrixRange_iff_exists_ucp_ambient, mem_minMatrixConvex_iff]
  constructor
  · rintro ⟨Φ, hΦ1, hΦval⟩
    let H : Fin 4 → CStarMatrix (Fin n) (Fin n) ℂ := fun k ↦ Φ (Pi.single k 1)
    have hH_nn (k : Fin 4) : 0 ≤ H k := by
      refine map_nonneg Φ (fun j ↦ ?_)
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
    have hH_sum : ∑ k : Fin 4, H k = 1 := by
      rw [← map_sum]
      have h1 : (∑ k : Fin 4, Pi.single k (1 : ℂ)) = (1 : Fin 4 → ℂ) := by
        ext j; simp [Pi.single_apply]
      rw [h1, hΦ1]
    have hgen : squareMinGen = ∑ k : Fin 4, squareMinGen k • Pi.single k (1 : ℂ) := by
      ext j; simp [Pi.single_apply]
    refine ⟨4, H, fun k _ ↦ squareMinGen k, fun k ↦ ⟨hH_nn k, ?_⟩, hH_sum, fun l ↦ ?_⟩
    · fin_cases k <;> simp [unitSquare, fourthRootsUnitary]
    · have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      rw [← hΦval 0]
      conv_lhs => rw [hgen]
      simp [H, map_sum, map_smul]
  · rintro ⟨m, h, lam, hpos, hsum1, ha_eq⟩
    let wt (j : Fin m) : Fin 4 → ℝ :=
      let p : ℝ := (1 + (lam j 0).re) / 2
      let q : ℝ := (1 + (lam j 0).im) / 2
      ![p * q, (1 - p) * q, (1 - p) * (1 - q), p * (1 - q)]
    have hwt_nn (j : Fin m) (k : Fin 4) : 0 ≤ wt j k := by
      have ⟨hre, him⟩ := (mem_unitSquare_iff (lam j)).mp (hpos j).2
      rw [abs_le] at hre him
      fin_cases k <;> dsimp [wt] <;> nlinarith
    have hwt_sum (j : Fin m) : ∑ k : Fin 4, wt j k = 1 := by
      simp [wt, Fin.sum_univ_four]; ring
    have hwt_val (j : Fin m) : ∑ k : Fin 4, (wt j k : ℂ) * squareMinGen k = lam j 0 := by
      simp only [Fin.sum_univ_four, wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        g0, g1, g2, g3]
      apply Complex.ext <;> simp <;> ring
    let H : Fin 4 → CStarMatrix (Fin n) (Fin n) ℂ := fun k ↦ ∑ j : Fin m, (wt j k : ℂ) • h j
    have hH_nn (k : Fin 4) : 0 ≤ H k :=
      Finset.sum_nonneg fun j _ ↦ by
        rw [Complex.coe_smul]; exact smul_nonneg (hwt_nn j k) (hpos j).1
    have hH_sum : ∑ k : Fin 4, H k = 1 := by
      dsimp only [H]
      rw [Finset.sum_comm]
      calc ∑ j : Fin m, ∑ k : Fin 4, (wt j k : ℂ) • h j
          = ∑ j : Fin m, (∑ k : Fin 4, (wt j k : ℂ)) • h j :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
        _ = ∑ j : Fin m, h j := Finset.sum_congr rfl fun j _ ↦ by
            rw [← Complex.ofReal_sum, hwt_sum j, Complex.ofReal_one, one_smul]
        _ = 1 := hsum1
    have hH_gen : ∑ k : Fin 4, squareMinGen k • H k = a 0 := by
      rw [ha_eq 0]; dsimp only [H]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1
      calc ∑ k : Fin 4, squareMinGen k * (wt j k : ℂ)
          = ∑ k : Fin 4, (wt j k : ℂ) * squareMinGen k :=
            Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = lam j 0 := hwt_val j
    refine ⟨cpOfFourPosAmbient H hH_nn, ?_, fun l ↦ ?_⟩
    · change ∑ k : Fin 4, (1 : ℂ) • H k = 1; simpa using hH_sum
    · have hl : l = 0 := Subsingleton.elim l 0
      subst hl; exact hH_gen

end SquareDefs

/-! ### Section 2: Choi–Li (2001) Characterization and $\varepsilon$-Decomposition -/

section ChoiLiAndo

private lemma twoByTwo_diag_eq_nonneg_iff {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {Q X : B} :
    (0 : CStarMatrix (Fin 2) (Fin 2) B) ≤ CStarMatrix.twoByTwo Q X X Q ↔
      0 ≤ Q + X ∧ 0 ≤ Q - X := by
  let W : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 1 1 1 (-1)
  have hW_sa : star W = W := by simp [W]
  have hconj_eq :
      star W * CStarMatrix.twoByTwo Q X X Q * W =
        CStarMatrix.twoByTwo ((2 : ℝ) • (Q + X)) 0 0 ((2 : ℝ) • (Q - X)) := by
    simp only [hW_sa, W, CStarMatrix.twoByTwo_mul, one_mul, mul_one, mul_neg, neg_mul]
    refine CStarMatrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    · rw [two_smul]; abel
    · abel
    · abel
    · rw [two_smul]; abel
  constructor
  · intro hM
    have hc := conjugate_nonneg_cstar hM W
    rw [hconj_eq, CStarMatrix.nonneg_twoByTwo_diag_iff] at hc
    refine ⟨?_, ?_⟩
    · simpa [smul_smul] using smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) hc.1
    · simpa [smul_smul] using smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) hc.2
  · rintro ⟨h1, h2⟩
    have hdiag : (0 : CStarMatrix (Fin 2) (Fin 2) B) ≤
        CStarMatrix.twoByTwo ((2 : ℝ) • (Q + X)) 0 0 ((2 : ℝ) • (Q - X)) :=
      CStarMatrix.nonneg_twoByTwo_diag_iff.mpr
        ⟨smul_nonneg zero_le_two h1, smul_nonneg zero_le_two h2⟩
    have hc := conjugate_nonneg_cstar hdiag W
    have hW_sq : W * W = (2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) B) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, CStarMatrix.twoByTwo_mul, two_smul]
    have hback : star W * CStarMatrix.twoByTwo ((2 : ℝ) • (Q + X)) 0 0 ((2 : ℝ) • (Q - X)) * W =
        (4 : ℝ) • CStarMatrix.twoByTwo Q X X Q := by
      rw [← hconj_eq, hW_sa]
      calc W * (W * CStarMatrix.twoByTwo Q X X Q * W) * W
          = (W * W) * CStarMatrix.twoByTwo Q X X Q * (W * W) := by noncomm_ring
        _ = (4 : ℝ) • CStarMatrix.twoByTwo Q X X Q := by
            rw [hW_sq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]; norm_num
    rw [hback] at hc
    simpa [smul_smul] using smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4) hc

private lemma exists_four_decomp_of_twoByTwo_ando {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {U V H : B} {r : ℝ} (hU : IsSelfAdjoint U) (hV : IsSelfAdjoint V)
    (hAndo : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
      CStarMatrix.twoByTwo (r • (1 : CStarMatrix (Fin 2) (Fin 2) B) +
          CStarMatrix.twoByTwo H 0 0 (-H))
        (CStarMatrix.twoByTwo 0 U V 0) (star (CStarMatrix.twoByTwo 0 U V 0))
        (r • (1 : CStarMatrix (Fin 2) (Fin 2) B) - CStarMatrix.twoByTwo H 0 0 (-H))) :
    0 ≤ r • (1 : B) + H + U ∧ 0 ≤ r • (1 : B) + H - U ∧
      0 ≤ r • (1 : B) - H + V ∧ 0 ≤ r • (1 : B) - H - V := by
  have hblock1 : (0 : CStarMatrix (Fin 2) (Fin 2) B) ≤
      CStarMatrix.twoByTwo (r • (1 : B) + H) U U (r • (1 : B) + H) := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    convert CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hAndo)
      (fun p : Fin 2 × Fin 2 ↦ if p = (0, 0) then v 0 else if p = (1, 1) then v 1 else 0) using 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.star_twoByTwo, hU.star_eq, hV.star_eq, sub_neg_eq_add]
  have hblock2 : (0 : CStarMatrix (Fin 2) (Fin 2) B) ≤
      CStarMatrix.twoByTwo (r • (1 : B) - H) V V (r • (1 : B) - H) := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    convert CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hAndo)
      (fun p : Fin 2 × Fin 2 ↦ if p = (0, 1) then v 0 else if p = (1, 0) then v 1 else 0) using 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.star_twoByTwo, hU.star_eq, hV.star_eq, sub_eq_add_neg]
  have ⟨h1, h2⟩ := twoByTwo_diag_eq_nonneg_iff.mp hblock1
  have ⟨h3, h4⟩ := twoByTwo_diag_eq_nonneg_iff.mp hblock2
  exact ⟨h1, h2, h3, h4⟩

private lemma symmetrize_ando_offdiag {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {U V : B} {r : ℝ} (hU : IsSelfAdjoint U) (hV : IsSelfAdjoint V)
    {H₀ : CStarMatrix (Fin 2) (Fin 2) B} (hH₀_sa : IsSelfAdjoint H₀)
    (hM : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
      CStarMatrix.twoByTwo (r • (1 : CStarMatrix (Fin 2) (Fin 2) B) + H₀)
        (CStarMatrix.twoByTwo 0 U V 0) (star (CStarMatrix.twoByTwo 0 U V 0))
        (r • (1 : CStarMatrix (Fin 2) (Fin 2) B) - H₀)) :
    ∃ K : B, IsSelfAdjoint K ∧
      0 ≤ r • (1 : B) + K + U ∧ 0 ≤ r • (1 : B) + K - U ∧
      0 ≤ r • (1 : B) - K + V ∧ 0 ≤ r • (1 : B) - K - V := by
  let Z : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 0 U V 0
  let J : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 1 0 0 (-1)
  have hJ_sa : star J = J := by simp [J]
  have hJ_sq : J * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, CStarMatrix.twoByTwo_mul]
  have hJZJ : J * Z * (-J) = Z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Z, CStarMatrix.twoByTwo_neg, CStarMatrix.twoByTwo_mul]
  let D : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B) :=
    CStarMatrix.twoByTwo J 0 0 (-J)
  have hD_sa : star D = D := by simp [D, hJ_sa]
  have hM1 : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
      CStarMatrix.twoByTwo (r • 1 + J * H₀ * J) Z (star Z) (r • 1 - J * H₀ * J) := by
    have hc := conjugate_nonneg_cstar hM D
    have hJz : (-J) * star Z * J = star Z := by
      simpa [star_mul, star_neg, hJ_sa, mul_assoc] using congrArg star hJZJ
    have hEq : star D * CStarMatrix.twoByTwo (r • 1 + H₀) Z (star Z) (r • 1 - H₀) * D =
        CStarMatrix.twoByTwo (r • 1 + J * H₀ * J) Z (star Z) (r • 1 - J * H₀ * J) := by
      rw [hD_sa]
      simp only [D, CStarMatrix.twoByTwo_mul, mul_zero, zero_mul, add_zero, zero_add]
      refine CStarMatrix.ext fun i j ↦ ?_
      match i, j with
      | 0, 0 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte]
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hJ_sq]
      | 0, 1 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        exact hJZJ
      | 1, 0 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        exact hJz
      | 1, 1 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        rw [neg_mul, mul_neg, neg_mul, neg_neg, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
          mul_one, hJ_sq]
    exact hEq ▸ hc
  let H1 : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo (H₀ 0 0) 0 0 (H₀ 1 1)
  have hH1_eq : (1 / 2 : ℝ) • (H₀ + J * H₀ * J) = H1 := by
    ext i j
    rw [CStarMatrix.smul_apply, CStarMatrix.add_apply]
    have hJHJ (a b : Fin 2) : (J * H₀ * J) a b =
        (if a = b then H₀ a b else -H₀ a b) := by
      fin_cases a <;> fin_cases b <;>
        simp [J, CStarMatrix.mul_apply, Fin.sum_univ_two]
    rw [hJHJ i j]
    fin_cases i <;> fin_cases j <;> simp [H1, ← two_smul ℝ, smul_smul]
  have havg_step (X Y : CStarMatrix (Fin 2) (Fin 2) B)
      (hX : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
        CStarMatrix.twoByTwo (r • 1 + X) Z (star Z) (r • 1 - X))
      (hY : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
        CStarMatrix.twoByTwo (r • 1 + Y) Z (star Z) (r • 1 - Y)) :
      (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
        CStarMatrix.twoByTwo (r • 1 + (1 / 2 : ℝ) • (X + Y)) Z (star Z)
          (r • 1 - (1 / 2 : ℝ) • (X + Y)) := by
    convert smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (add_nonneg hX hY) using 1
    refine CStarMatrix.ext fun i j ↦ ?_
    match i, j with
    | 0, 0 =>
      simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.twoByTwo_apply,
        ↓reduceIte]
      rw [show (r • (1 : CStarMatrix (Fin 2) (Fin 2) B) + X) + (r • 1 + Y) =
          (2 * r) • 1 + (X + Y) by rw [mul_smul, two_smul]; abel]
      simp only [smul_add, smul_smul]
      rw [show (1 / 2 : ℝ) * (2 * r) = r by ring]
    | 0, 1 =>
      simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.twoByTwo_apply,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      rw [← two_smul ℝ Z, smul_smul]; norm_num
    | 1, 0 =>
      simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.twoByTwo_apply,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      rw [← two_smul ℝ (star Z), smul_smul]; norm_num
    | 1, 1 =>
      simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.twoByTwo_apply,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      rw [show (r • (1 : CStarMatrix (Fin 2) (Fin 2) B) - X) + (r • 1 - Y) =
          (2 * r) • 1 - (X + Y) by rw [mul_smul, two_smul]; abel, smul_sub, smul_smul,
        show (1 / 2 : ℝ) * (2 * r) = r by ring]
  have hMdiag : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
      CStarMatrix.twoByTwo (r • 1 + H1) Z (star Z) (r • 1 - H1) :=
    hH1_eq ▸ havg_step H₀ (J * H₀ * J) hM hM1
  -- Swap blocks via `S = twoByTwo 0 1 1 0` in `M_2(B)` and outer swap `E = twoByTwo 0 S S 0`.
  let S : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 0 1 1 0
  have hS_sa : star S = S := by simp [S]
  have hS_sq : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, CStarMatrix.twoByTwo_mul]
  have hSZS : S * star Z * S = Z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Z, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul, hU.star_eq, hV.star_eq]
  let E : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B) :=
    CStarMatrix.twoByTwo 0 S S 0
  have hE_sa : star E = E := by simp [E, hS_sa]
  have hMswap : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
      CStarMatrix.twoByTwo (r • 1 + (-(S * H1 * S))) Z (star Z) (r • 1 - (-(S * H1 * S))) := by
    have hc := conjugate_nonneg_cstar hMdiag E
    have hSz : S * Z * S = star Z := by
      simpa [star_mul, hS_sa, mul_assoc] using congrArg star hSZS
    have hEq : star E * CStarMatrix.twoByTwo (r • 1 + H1) Z (star Z) (r • 1 - H1) * E =
        CStarMatrix.twoByTwo (r • 1 + (-(S * H1 * S))) Z (star Z) (r • 1 - (-(S * H1 * S))) := by
      rw [hE_sa]
      simp only [E, CStarMatrix.twoByTwo_mul, mul_zero, zero_mul, add_zero, zero_add]
      refine CStarMatrix.ext fun i j ↦ ?_
      match i, j with
      | 0, 0 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte]
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hS_sq, sub_eq_add_neg]
      | 0, 1 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        exact hSZS
      | 1, 0 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        exact hSz
      | 1, 1 =>
        simp only [CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hS_sq, sub_neg_eq_add]
    exact hEq ▸ hc
  let K : B := (1 / 2 : ℝ) • (H₀ 0 0 - H₀ 1 1)
  have hK_sa : IsSelfAdjoint K := by
    have h0 : IsSelfAdjoint (H₀ 0 0) := by
      rw [isSelfAdjoint_iff]
      simpa [CStarMatrix.star_apply] using
        congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) B ↦ M 0 0) hH₀_sa.star_eq
    have h1 : IsSelfAdjoint (H₀ 1 1) := by
      rw [isSelfAdjoint_iff]
      simpa [CStarMatrix.star_apply] using
        congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) B ↦ M 1 1) hH₀_sa.star_eq
    exact (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (h0.sub h1)
  have hK_eq : (1 / 2 : ℝ) • (H1 + (-(S * H1 * S))) = CStarMatrix.twoByTwo K 0 0 (-K) := by
    ext i j
    have hSH1S : S * H1 * S = CStarMatrix.twoByTwo (H₀ 1 1) 0 0 (H₀ 0 0) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [S, H1, CStarMatrix.twoByTwo_mul]
    rw [← sub_eq_add_neg, hSH1S]
    fin_cases i <;> fin_cases j <;> simp [K, H1, smul_sub, sub_eq_add_neg]
  have hMfinal : (0 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) B)) ≤
      CStarMatrix.twoByTwo (r • 1 + CStarMatrix.twoByTwo K 0 0 (-K)) Z (star Z)
        (r • 1 - CStarMatrix.twoByTwo K 0 0 (-K)) :=
    hK_eq ▸ havg_step H1 (-(S * H1 * S)) hMdiag hMswap
  have ⟨h1, h2, h3, h4⟩ := exists_four_decomp_of_twoByTwo_ando hU hV hMfinal
  exact ⟨K, hK_sa, h1, h2, h3, h4⟩

private lemma four_pos_of_symmetrized_ando {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {y K : B} {r : ℝ}
    (h1 : 0 ≤ r • (1 : B) + K + ((1 / 2 : ℂ) • (y + star y) +
      (-(1 / 2 : ℂ) * Complex.I) • (y - star y)))
    (h2 : 0 ≤ r • (1 : B) + K - ((1 / 2 : ℂ) • (y + star y) +
      (-(1 / 2 : ℂ) * Complex.I) • (y - star y)))
    (h3 : 0 ≤ r • (1 : B) - K + ((1 / 2 : ℂ) • (y + star y) -
      (-(1 / 2 : ℂ) * Complex.I) • (y - star y)))
    (h4 : 0 ≤ r • (1 : B) - K - ((1 / 2 : ℂ) • (y + star y) -
      (-(1 / 2 : ℂ) * Complex.I) • (y - star y))) :
    ∃ H : Fin 4 → B, (∀ k : Fin 4, 0 ≤ H k) ∧
      (∑ k : Fin 4, H k = algebraMap ℂ B (r : ℂ)) ∧
      (∑ k : Fin 4, squareMinGen k • H k = y) := by
  let a : B := (1 / 2 : ℂ) • (y + star y)
  let b : B := (-(1 / 2 : ℂ) * Complex.I) • (y - star y)
  have hy_eq : y = a + Complex.I • b := by
    dsimp only [a, b]
    rw [smul_smul, show Complex.I * (-(1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) by
      linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add,
      show (y + star y) + (y - star y) = (2 : ℂ) • y by rw [two_smul]; abel, smul_smul]
    norm_num
  let H : Fin 4 → B :=
    ![(1 / 4 : ℝ) • (r • 1 + K + (a + b)),
      (1 / 4 : ℝ) • (r • 1 - K - (a - b)),
      (1 / 4 : ℝ) • (r • 1 + K - (a + b)),
      (1 / 4 : ℝ) • (r • 1 - K + (a - b))]
  obtain ⟨g0, g1, g2, g3⟩ := squareMinGen_vals
  refine ⟨H, fun k ↦ ?_, ?_, ?_⟩
  · fin_cases k
    · exact smul_nonneg (by positivity) h1
    · exact smul_nonneg (by positivity) h4
    · exact smul_nonneg (by positivity) h2
    · exact smul_nonneg (by positivity) h3
  · simp only [Fin.sum_univ_four, H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← smul_add]
    have h4eq : (r • (1 : B) + K + (a + b)) + (r • 1 - K - (a - b)) +
        (r • 1 + K - (a + b)) + (r • 1 - K + (a - b)) = (4 : ℝ) • (r • (1 : B)) := by
      have h4' : (4 : ℝ) = 1 + 1 + 1 + 1 := by norm_num
      rw [h4', add_smul, add_smul, add_smul, one_smul]; abel
    rw [h4eq, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul, ← Complex.coe_smul,
      ← Algebra.algebraMap_eq_smul_one]
  · simp only [Fin.sum_univ_four, H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      g0, g1, g2, g3, ← Complex.coe_smul (1 / 4 : ℝ), smul_smul]
    let c₀ : ℂ := (1 + Complex.I) / 4
    let c₁ : ℂ := (-1 + Complex.I) / 4
    let c₂ : ℂ := (-1 - Complex.I) / 4
    let c₃ : ℂ := (1 - Complex.I) / 4
    have hc0 : (1 + Complex.I) * ((1 / 4 : ℝ) : ℂ) = c₀ := by dsimp [c₀]; push_cast; ring
    have hc1 : (-1 + Complex.I) * ((1 / 4 : ℝ) : ℂ) = c₁ := by dsimp [c₁]; push_cast; ring
    have hc2 : (-1 - Complex.I) * ((1 / 4 : ℝ) : ℂ) = c₂ := by dsimp [c₂]; push_cast; ring
    have hc3 : (1 - Complex.I) * ((1 / 4 : ℝ) : ℂ) = c₃ := by dsimp [c₃]; push_cast; ring
    rw [hc0, hc1, hc2, hc3]
    have hrearr :
        c₀ • (r • (1 : B) + K + (a + b)) + c₁ • (r • 1 - K - (a - b)) +
          c₂ • (r • 1 + K - (a + b)) + c₃ • (r • 1 - K + (a - b)) =
        (c₀ + c₁ + c₂ + c₃) • (r • (1 : B)) + (c₀ - c₁ + c₂ - c₃) • K +
          (c₀ - c₁ - c₂ + c₃) • a + (c₀ + c₁ - c₂ - c₃) • b := by
      simp only [smul_add, smul_sub, add_smul, sub_smul]; abel
    rw [hrearr, show c₀ + c₁ + c₂ + c₃ = 0 by dsimp [c₀, c₁, c₂, c₃]; ring,
      show c₀ - c₁ + c₂ - c₃ = 0 by dsimp [c₀, c₁, c₂, c₃]; ring,
      show c₀ - c₁ - c₂ + c₃ = 1 by dsimp [c₀, c₁, c₂, c₃]; ring,
      show c₀ + c₁ - c₂ - c₃ = Complex.I by dsimp [c₀, c₁, c₂, c₃]; ring,
      zero_smul, zero_smul, zero_add, zero_add, one_smul, ← hy_eq]

private lemma exists_four_pos_of_hasNumericalRadiusLeOne_eps {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {y : B}
    (hy : HasNumericalRadiusLeOne (CStarMatrix.twoByTwo 0
      ((1 / 2 : ℂ) • (y + star y) + (-(1 / 2 : ℂ) * Complex.I) • (y - star y))
      ((1 / 2 : ℂ) • (y + star y) - (-(1 / 2 : ℂ) * Complex.I) • (y - star y)) 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Fin 4 → B, (∀ k : Fin 4, 0 ≤ H k) ∧
      (∑ k : Fin 4, H k = algebraMap ℂ B ((1 + ε : ℝ) : ℂ)) ∧
      (∑ k : Fin 4, squareMinGen k • H k = y) := by
  let a : B := (1 / 2 : ℂ) • (y + star y)
  let b : B := (-(1 / 2 : ℂ) * Complex.I) • (y - star y)
  have ha : IsSelfAdjoint a := by
    rw [isSelfAdjoint_iff]; dsimp only [a]; rw [star_smul, star_add, star_star]; simp [add_comm]
  have hb : IsSelfAdjoint b := by
    rw [isSelfAdjoint_iff]; dsimp only [b]; rw [star_smul, star_sub, star_star,
      show star (-(1 / 2 : ℂ) * Complex.I) = -(-(1 / 2 : ℂ) * Complex.I) by simp [Complex.conj_I],
      neg_smul, ← smul_neg, neg_sub]
  obtain ⟨H₀, hH₀_sa, hAndo⟩ :=
    hasNumericalRadiusLeOne_iff_forall_pos_exists_twoByTwo_nonneg.mp hy ε hε
  obtain ⟨K, -, h1, h2, h3, h4⟩ := symmetrize_ando_offdiag (ha.add hb) (ha.sub hb) hH₀_sa hAndo
  exact four_pos_of_symmetrized_ando h1 h2 h3 h4

private lemma hasNumericalRadiusLeOne_squareMin_aux {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (φ : squareMinOpSys →ₗ[ℂ] B)
    (hφ : squareMinOpSys.IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _) φ) :
    let y : B := φ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩
    HasNumericalRadiusLeOne (CStarMatrix.twoByTwo 0
      ((1 / 2 : ℂ) • (y + star y) + (-(1 / 2 : ℂ) * Complex.I) • (y - star y))
      ((1 / 2 : ℂ) • (y + star y) - (-(1 / 2 : ℂ) * Complex.I) • (y - star y)) 0) := by
  intro y θ
  let u₀ : Fin 4 → ℂ := squareMinRealGen + squareMinImagGen
  let v₀ : Fin 4 → ℂ := squareMinRealGen - squareMinImagGen
  have hu₀_mem : u₀ ∈ squareMinOpSys := add_mem squareMinRealGen_mem squareMinImagGen_mem
  have hv₀_mem : v₀ ∈ squareMinOpSys := sub_mem squareMinRealGen_mem squareMinImagGen_mem
  have hu₀_vals : u₀ = ![2, 0, -2, 0] := by
    ext k; fin_cases k <;> simp [u₀, squareMinRealGen, squareMinImagGen] <;> ring
  have hv₀_vals : v₀ = ![0, -2, 0, 2] := by
    ext k; fin_cases k <;> simp [v₀, squareMinRealGen, squareMinImagGen] <;> ring
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_star : star z = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hz_norm : ‖z‖ = 1 := by simp [z]
  let w₀ : squareMinOpSys := -((1 / 2 : ℂ) • (z • ⟨u₀, hu₀_mem⟩ + star z • ⟨v₀, hv₀_mem⟩))
  let M : CStarMatrix (Fin 2) (Fin 2) squareMinOpSys :=
    CStarMatrix.twoByTwo ⟨1, Submodule.one_mem_opSysOfTuple _⟩ w₀
      ⟨star (w₀ : Fin 4 → ℂ), (Submodule.isOperatorSystem_opSysOfTuple _).star_mem w₀.2⟩
      ⟨1, Submodule.one_mem_opSysOfTuple _⟩
  have hM_nn : 0 ≤ M.map squareMinOpSys.subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v k
    have hnorm_k : ‖(w₀ : Fin 4 → ℂ) k‖ ≤ 1 := by
      have hwk : (w₀ : Fin 4 → ℂ) k = -((1 / 2 : ℂ) * (z * u₀ k + star z * v₀ k)) := rfl
      rw [hwk, hu₀_vals, hv₀_vals]
      fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add]
      · rw [show -((1 / 2 : ℂ) * (z * 2)) = -z by ring, norm_neg, hz_norm]
      · rw [show -((1 / 2 : ℂ) * (star z * -2)) = star z by ring, norm_star, hz_norm]
      · rw [show -((1 / 2 : ℂ) * (z * -2)) = z by ring, hz_norm]
      · rw [show -((1 / 2 : ℂ) * (star z * 2)) = -star z by ring, norm_neg, norm_star, hz_norm]
    have hmat_k : (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤
        CStarMatrix.twoByTwo 1 ((w₀ : Fin 4 → ℂ) k) (star ((w₀ : Fin 4 → ℂ) k)) 1 :=
      (CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one _).mpr hnorm_k
    have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hmat_k (fun i ↦ v i k)
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
          star (v i) * (M.map squareMinOpSys.subtype) i j * v j) k =
        ∑ i : Fin 2, ∑ j : Fin 2, star (v i k) *
          CStarMatrix.twoByTwo 1 ((w₀ : Fin 4 → ℂ) k) (star ((w₀ : Fin 4 → ℂ) k)) 1 i j *
            v j k := by
      simp only [Finset.sum_apply, Fin.sum_univ_two, M, CStarMatrix.map_apply,
        CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]; rfl
    exact hsum ▸ hq
  have hφM := hφ.2 2 M hM_nn
  have hφ_real : φ ⟨squareMinRealGen, squareMinRealGen_mem⟩ = (1 / 2 : ℂ) • (y + star y) := by
    rw [show (⟨squareMinRealGen, squareMinRealGen_mem⟩ : squareMinOpSys) =
        (1 / 2 : ℂ) • (⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ +
          ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩) from
      Subtype.ext squareMinRealGen_eq, map_smul, map_add,
      hφ.map_star (Submodule.apply_mem_opSysOfTuple _ 0)]
  have hφ_imag : φ ⟨squareMinImagGen, squareMinImagGen_mem⟩ =
      (-(1 / 2 : ℂ) * Complex.I) • (y - star y) := by
    rw [show (⟨squareMinImagGen, squareMinImagGen_mem⟩ : squareMinOpSys) =
        (-(1 / 2 : ℂ) * Complex.I) • (⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ -
          ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩) from
      Subtype.ext squareMinImagGen_eq, map_smul, map_sub,
      hφ.map_star (Submodule.apply_mem_opSysOfTuple _ 0)]
  have hφ_u₀ : φ ⟨u₀, hu₀_mem⟩ =
      (1 / 2 : ℂ) • (y + star y) + (-(1 / 2 : ℂ) * Complex.I) • (y - star y) := by
    change φ (⟨squareMinRealGen, squareMinRealGen_mem⟩ +
      ⟨squareMinImagGen, squareMinImagGen_mem⟩) = _
    rw [map_add, hφ_real, hφ_imag]
  have hφ_v₀ : φ ⟨v₀, hv₀_mem⟩ =
      (1 / 2 : ℂ) • (y + star y) - (-(1 / 2 : ℂ) * Complex.I) • (y - star y) := by
    change φ (⟨squareMinRealGen, squareMinRealGen_mem⟩ -
      ⟨squareMinImagGen, squareMinImagGen_mem⟩) = _
    rw [map_sub, hφ_real, hφ_imag]
  rw [← sub_nonneg]
  convert hφM using 1
  refine CStarMatrix.ext fun i j ↦ ?_
  rw [CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
    CStarMatrix.smul_apply, CStarMatrix.map_apply]
  have hφ_w₀ : φ w₀ = -((1 / 2 : ℂ) • (z • φ ⟨u₀, hu₀_mem⟩ + star z • φ ⟨v₀, hv₀_mem⟩)) := by
    dsimp only [w₀]; rw [map_neg, map_smul, map_add, map_smul, map_smul]
  have hφ_sw₀ :
      φ ⟨star (w₀ : Fin 4 → ℂ), (Submodule.isOperatorSystem_opSysOfTuple _).star_mem w₀.2⟩ =
      star (φ w₀) := hφ.map_star w₀.2
  have hu_sa : star (φ ⟨u₀, hu₀_mem⟩) = φ ⟨u₀, hu₀_mem⟩ := by
    rw [← hφ.map_star hu₀_mem]; congr 1; apply Subtype.ext
    change star u₀ = u₀; rw [hu₀_vals]; ext k; fin_cases k <;> simp
  have hv_sa : star (φ ⟨v₀, hv₀_mem⟩) = φ ⟨v₀, hv₀_mem⟩ := by
    rw [← hφ.map_star hv₀_mem]; congr 1; apply Subtype.ext
    change star v₀ = v₀; rw [hv₀_vals]; ext k; fin_cases k <;> simp
  match i, j with
  | 0, 0 => simp [M, hφ.map_one, CStarMatrix.star_twoByTwo]
  | 0, 1 =>
    simp only [M, CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      CStarMatrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), zero_sub,
      CStarMatrix.star_twoByTwo, hφ_w₀, hφ_u₀, hφ_v₀, z, hz_star]
    rw [show star ((1 / 2 : ℂ) • (y + star y) - (-(1 / 2 : ℂ) * Complex.I) • (y - star y)) =
        (1 / 2 : ℂ) • (y + star y) - (-(1 / 2 : ℂ) * Complex.I) • (y - star y) from
      hφ_v₀ ▸ hv_sa]
  | 1, 0 =>
    simp only [M, CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      CStarMatrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), zero_sub,
      CStarMatrix.star_twoByTwo]
    conv_rhs =>
      rw [hφ_sw₀, hφ_w₀, star_neg, star_smul, star_add, star_smul, star_smul, star_star, hu_sa,
        hv_sa, hφ_u₀, hφ_v₀, hz_star, show star (1 / 2 : ℂ) = 1 / 2 by norm_num]
    rw [show star ((1 / 2 : ℂ) • (y + star y) + (-(1 / 2 : ℂ) * Complex.I) • (y - star y)) =
        (1 / 2 : ℂ) • (y + star y) + (-(1 / 2 : ℂ) * Complex.I) • (y - star y) from
        hφ_u₀ ▸ hu_sa, add_comm]
  | 1, 1 => simp [M, hφ.map_one, CStarMatrix.star_twoByTwo]

/-- **Choi–Li (2001, Theorem 2.5)**: for an `n × n` complex matrix `y` with
self-adjoint real and imaginary parts `a = (1 / 2) • (y + star y)` and
`b = (-(1 / 2) * I) • (y - star y)`, the 1-tuple `fun _ ↦ y` belongs to
`minMatrixConvex unitSquare n` if and only if the $2 \times 2$ block matrix
`CStarMatrix.twoByTwo 0 (a + b) (a - b) 0` has numerical radius at most `1`. -/
theorem mem_minMatrixConvex_unitSquare_iff_hasNumericalRadiusLeOne {n : ℕ}
    (y : CStarMatrix (Fin n) (Fin n) ℂ) :
    (fun _ : Fin 1 ↦ y) ∈ minMatrixConvex unitSquare n ↔
      HasNumericalRadiusLeOne (CStarMatrix.twoByTwo 0
        ((1 / 2 : ℂ) • (y + star y) + (-(1 / 2 : ℂ) * Complex.I) • (y - star y))
        ((1 / 2 : ℂ) • (y + star y) - (-(1 / 2 : ℂ) * Complex.I) • (y - star y)) 0) := by
  rw [← matrixRange_squareMinGen_eq_minMatrixConvex_unitSquare]
  constructor
  · rintro ⟨φ, hφ, hval⟩
    have hy : φ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ = y := hval 0
    exact hy ▸ hasNumericalRadiusLeOne_squareMin_aux φ hφ
  · intro hy
    let a : CStarMatrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (y + star y)
    let b : CStarMatrix (Fin n) (Fin n) ℂ := (-(1 / 2 : ℂ) * Complex.I) • (y - star y)
    have ha : IsSelfAdjoint a := by
      rw [isSelfAdjoint_iff]; dsimp only [a]; rw [star_smul, star_add, star_star]; simp [add_comm]
    have hb : IsSelfAdjoint b := by
      rw [isSelfAdjoint_iff]; dsimp only [b]; rw [star_smul, star_sub, star_star,
        show star (-(1 / 2 : ℂ) * Complex.I) = -(-(1 / 2 : ℂ) * Complex.I) by simp [Complex.conj_I],
        neg_smul, ← smul_neg, neg_sub]
    have : FiniteDimensional ℂ (CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) ℂ)) := by
      have : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
        Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin n) (n := Fin n) (A := ℂ))
      exact Module.Finite.equiv (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin 2) (n := Fin 2)
        (A := CStarMatrix (Fin n) (Fin n) ℂ))
    obtain ⟨H₀, hH₀_sa, hAndo⟩ :=
      hasNumericalRadiusLeOne_iff_exists_twoByTwo_nonneg_of_finiteDimensional.mp hy
    have hAndo1 : (0 : CStarMatrix (Fin 2) (Fin 2)
        (CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) ℂ))) ≤
        CStarMatrix.twoByTwo ((1 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) _) + H₀)
          (CStarMatrix.twoByTwo 0 (a + b) (a - b) 0)
          (star (CStarMatrix.twoByTwo 0 (a + b) (a - b) 0))
          ((1 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) _) - H₀) := by
      rw [one_smul]; exact hAndo
    obtain ⟨K, -, h1, h2, h3, h4⟩ := symmetrize_ando_offdiag (ha.add hb) (ha.sub hb) hH₀_sa hAndo1
    obtain ⟨H, hH_nn, hH_sum, hH_gen⟩ := four_pos_of_symmetrized_ando h1 h2 h3 h4
    rw [matrixRange_squareMinGen_eq_minMatrixConvex_unitSquare, mem_minMatrixConvex_iff]
    refine ⟨4, H, fun k _ ↦ squareMinGen k, fun k ↦ ⟨hH_nn k, ?_⟩, ?_, fun l ↦ ?_⟩
    · fin_cases k <;> simp [unitSquare, fourthRootsUnitary]
    · rw [Complex.ofReal_one, map_one] at hH_sum; exact hH_sum
    · have hl : l = 0 := Subsingleton.elim l 0; subst hl; exact hH_gen.symm

end ChoiLiAndo

/-! ### Section 3: Lifting Property of `squareMinOpSys` -/

section SquareMinLifting

private def cpOfFourPos {B : Type*} [CStarAlgebra B] (K : Fin 4 → B) :
    squareMinOpSys →ₗ[ℂ] B where
  toFun f := ∑ k : Fin 4, f.1 k • K k
  map_add' f g := by simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_smul]

private lemma isCompletelyPositiveOn_cpOfFourPos {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (K : Fin 4 → B) (hK : ∀ k : Fin 4, 0 ≤ K k) :
    PaperLib.Submodule.IsCompletelyPositiveOn squareMinOpSys (cpOfFourPos K) := fun _ M hM ↦
  (show M.map (cpOfFourPos K) = (M.map squareMinOpSys.subtype).map (cpOfFourPosAmbient K hK) by
    ext i j; rfl) ▸ (cpOfFourPosAmbient K hK).map_cstarMatrix_nonneg _ hM

private lemma cfc_inv_sqrt_shift {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : B} (hS : 0 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : B, 0 ≤ E ∧ E * (S + ε • (1 : B)) * E = 1 ∧ (S + ε • (1 : B)) * (E * E) = 1 := by
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (t + ε))⁻¹
  have hg_cont : ContinuousOn g (spectrum ℝ S) :=
    ContinuousOn.inv₀
      (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn fun t ht ↦
      (Real.sqrt_pos.mpr (by linarith [spectrum_nonneg_of_nonneg hS ht])).ne'
  let E : B := cfc g S
  have hE_nn : 0 ≤ E := cfc_nonneg fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hSe : S + ε • (1 : B) = cfc (fun t : ℝ ↦ t + ε) S := by
    rw [cfc_add S (fun t : ℝ ↦ t) (fun _ ↦ ε) continuousOn_id continuousOn_const,
      cfc_id' ℝ S hS.isSelfAdjoint, cfc_const ε S, Algebra.algebraMap_eq_smul_one]
  have hEE : E * E = cfc (fun t : ℝ ↦ (t + ε)⁻¹) S := by
    rw [← cfc_mul g g S hg_cont hg_cont]
    exact cfc_congr fun t ht ↦ by
      dsimp only [g]
      rw [← mul_inv_rev, Real.mul_self_sqrt (by linarith [spectrum_nonneg_of_nonneg hS ht])]
  have hmul1 : (S + ε • (1 : B)) * (E * E) = 1 := by
    rw [hSe, hEE, ← cfc_mul (fun t : ℝ ↦ t + ε) (fun t : ℝ ↦ (t + ε)⁻¹) S
      (continuous_id.add continuous_const).continuousOn
      ((continuous_id.add continuous_const).continuousOn.inv₀ fun t ht ↦
        (by linarith [spectrum_nonneg_of_nonneg hS ht] : (0 : ℝ) < t + ε).ne')]
    have hc : cfc (fun t : ℝ ↦ (t + ε) * (t + ε)⁻¹) S = cfc (fun _ : ℝ ↦ (1 : ℝ)) S :=
      cfc_congr fun t ht ↦ mul_inv_cancel₀
        (by linarith [spectrum_nonneg_of_nonneg hS ht] : (0 : ℝ) < t + ε).ne'
    rw [hc, cfc_const_one ℝ S]
  have hmul2 : E * (S + ε • (1 : B)) * E = 1 := by
    rw [hSe, ← cfc_mul g (fun t : ℝ ↦ t + ε) S hg_cont
      (continuous_id.add continuous_const).continuousOn,
      ← cfc_mul (fun t : ℝ ↦ g t * (t + ε)) g S
        (hg_cont.mul (continuous_id.add continuous_const).continuousOn) hg_cont]
    have hc : cfc (fun t : ℝ ↦ g t * (t + ε) * g t) S = cfc (fun _ : ℝ ↦ (1 : ℝ)) S :=
      cfc_congr fun t ht ↦ by
        have hpos : 0 < t + ε := by linarith [spectrum_nonneg_of_nonneg hS ht]
        dsimp only [g]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        exact (Real.sq_sqrt hpos.le).symm
    rw [hc, cfc_const_one ℝ S]
  exact ⟨E, hE_nn, hmul2, hmul1⟩

private lemma norm_smul_quotient_le_sq {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    [IsClosed (I : Set B)] (c : ℂ) (q : B ⧸ I) : ‖c • q‖ ≤ ‖c‖ * ‖q‖ := by
  rw [Algebra.smul_def]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg q))
  have hcomm : algebraMap ℂ (B ⧸ I) c = TwoSidedIdeal.Quotient.mk I (algebraMap ℂ B c) := by
    rw [← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
    exact ((TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I).commutes c).symm
  rw [hcomm]
  refine (TwoSidedIdeal.Quotient.norm_mk_le I (algebraMap ℂ B c)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, norm_smul]
  by_cases hnt : Nontrivial B
  · rw [norm_one, mul_one]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (1 : B) 0, norm_zero, mul_zero]; exact norm_nonneg c

private lemma smul_sub_quotient_sq {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c : ℂ) (q₁ q₂ : B ⧸ I) : c • (q₁ - q₂) = c • q₁ - c • q₂ := by
  simp only [Algebra.smul_def, mul_sub]

private lemma smul_add_quotient_sq {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c : ℂ) (q₁ q₂ : B ⧸ I) : c • (q₁ + q₂) = c • q₁ + c • q₂ := by
  simp only [Algebra.smul_def, mul_add]

private lemma sub_smul_quotient_sq {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c d : ℂ) (q : B ⧸ I) : (c - d) • q = c • q - d • q := by
  simp only [Algebra.smul_def, map_sub, sub_mul]

private lemma one_smul_quotient_sq {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (q : B ⧸ I) : (1 : ℂ) • q = q := by simp only [Algebra.smul_def, map_one, one_mul]

private lemma smul_comm_quotient_sq {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B)
    (c d : ℂ) (q : B ⧸ I) : c • d • q = d • c • q := by
  simp only [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm]

/-- **Lifting property of the minimal noncommutative square $\mathcal{O}_{w + iw}$**:
for every target $C^*$-algebra universe `v`, `squareMinOpSys` satisfies
`Submodule.HasLiftingProperty`. -/
theorem hasLiftingProperty_squareMinOpSys.{v} :
    squareMinOpSys.HasLiftingProperty.{0, v} (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro B _ _ _ I _ _ _ φ hφ
  let _ : NonUnitalContinuousFunctionalCalculus ℝ (B ⧸ I) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
  let _ : NonnegSpectrumClass ℝ (B ⧸ I) := CStarAlgebra.instNonnegSpectrumClass'
  let S := squareMinOpSys
  let hS := Submodule.isOperatorSystem_opSysOfTuple (fun _ : Fin 1 ↦ squareMinGen)
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_opSysOfTuple _
  have : ProperSpace S := FiniteDimensional.proper_rclike ℂ S
  have : TopologicalSpace.SeparableSpace S := inferInstance
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let q : B ⧸ I := φ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩
  have hq_num := hasNumericalRadiusLeOne_squareMin_aux φ hφ
  have happrox_gen : ∀ {δ : ℝ}, 0 < δ →
      ∃ ψ : S →ₗ[ℂ] B, S.IsUCPOn hS ψ ∧
        ‖π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q‖ < δ := by
    intro δ hδ
    let ε : ℝ := δ / (2 * (‖q‖ + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨H, hH_nn, hH_sum, hH_gen⟩ := exists_four_pos_of_hasNumericalRadiusLeOne_eps hq_num hε
    have hlift_pos (k : Fin 4) : ∃ T : B, 0 ≤ T ∧ π T = H k := by
      obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hH_nn k)
      obtain ⟨s, hs⟩ := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I r
      exact ⟨star s * s, star_mul_self_nonneg s, by rw [map_mul, map_star, hs, ← hr]⟩
    choose T hT_nn hπT using hlift_pos
    let SumT : B := ∑ k : Fin 4, T k
    have hSumT_nn : 0 ≤ SumT := Finset.sum_nonneg fun k _ ↦ hT_nn k
    obtain ⟨E, hE_nn, hE_sand, hE_inv⟩ := cfc_inv_sqrt_shift hSumT_nn hε
    have hπ_r (t : ℝ) : π (t • (1 : B)) = algebraMap ℂ (B ⧸ I) (t : ℂ) := by
      rw [← Complex.coe_smul, map_smul, map_one, Algebra.smul_def, mul_one]
    have hπ_r_nn {t : ℝ} (ht : 0 ≤ t) : (0 : B ⧸ I) ≤ algebraMap ℂ (B ⧸ I) (t : ℂ) := by
      rw [← hπ_r t]; exact map_nonneg π (smul_nonneg ht zero_le_one)
    have hπSum : π (SumT + ε • (1 : B)) = algebraMap ℂ (B ⧸ I) ((1 + 2 * ε : ℝ) : ℂ) := by
      have h1 : π SumT = algebraMap ℂ (B ⧸ I) ((1 + ε : ℝ) : ℂ) := by
        rw [show π SumT = ∑ k : Fin 4, H k by simp only [SumT, map_sum, hπT]]; exact hH_sum
      rw [map_add, h1, hπ_r ε, ← map_add]; congr 1; push_cast; ring
    have hπEE : π (E * E) = algebraMap ℂ (B ⧸ I) (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) := by
      have h1 : algebraMap ℂ (B ⧸ I) ((1 + 2 * ε : ℝ) : ℂ) * π (E * E) = 1 := by
        simpa [map_mul, map_one, hπSum] using congrArg π hE_inv
      have h2 := congrArg (algebraMap ℂ (B ⧸ I) (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) * ·) h1
      rw [← mul_assoc, ← map_mul, mul_one] at h2
      have hinv : (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) * ((1 + 2 * ε : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ (by positivity : (1 + 2 * ε : ℝ) ≠ 0)
      rw [hinv, map_one, one_mul] at h2; exact h2
    have hπE : π E = algebraMap ℂ (B ⧸ I) (((Real.sqrt (1 + 2 * ε))⁻¹ : ℝ) : ℂ) := by
      let c : ℝ := (Real.sqrt (1 + 2 * ε))⁻¹
      have h1 : CFC.sqrt (algebraMap ℂ (B ⧸ I) (((1 + 2 * ε)⁻¹ : ℝ) : ℂ)) = π E :=
        (CFC.sqrt_eq_iff _ _ (hπ_r_nn (by positivity)) (map_nonneg π hE_nn)).mpr
          (by rw [← map_mul, hπEE])
      have h2 : CFC.sqrt (algebraMap ℂ (B ⧸ I) (((1 + 2 * ε)⁻¹ : ℝ) : ℂ)) =
          algebraMap ℂ (B ⧸ I) (c : ℂ) :=
        (CFC.sqrt_eq_iff _ _ (hπ_r_nn (by positivity))
          (hπ_r_nn (inv_nonneg.mpr (Real.sqrt_nonneg _)))).mpr <| by
          rw [← map_mul]; congr 1
          exact_mod_cast show c * c = (1 + 2 * ε)⁻¹ by
            dsimp only [c]; rw [← mul_inv_rev, Real.mul_self_sqrt (by positivity)]
      exact h1.symm.trans h2
    let K : Fin 4 → B := fun k ↦ E * T k * E + (ε / 4 : ℝ) • (E * E)
    have hK_nn (k : Fin 4) : 0 ≤ K k :=
      add_nonneg (by simpa [hE_nn.isSelfAdjoint.star_eq] using conjugate_nonneg_cstar (hT_nn k) E)
        (smul_nonneg (by positivity)
          (by simpa [hE_nn.isSelfAdjoint.star_eq] using star_mul_self_nonneg E))
    have hK_sum : ∑ k : Fin 4, K k = 1 := by
      simp only [K, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        show ((4 : ℕ) : ℝ) * (ε / 4) = ε by push_cast; ring]
      calc E * SumT * E + ε • (E * E) = E * (SumT + ε • (1 : B)) * E := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
        _ = 1 := hE_sand
    let ψ : S →ₗ[ℂ] B := cpOfFourPos K
    have hψ_ucp : S.IsUCPOn hS ψ :=
      ⟨by change ∑ k : Fin 4, (1 : ℂ) • K k = 1; simpa using hK_sum,
       isCompletelyPositiveOn_cpOfFourPos K hK_nn⟩
    refine ⟨ψ, hψ_ucp, ?_⟩
    have hπK (k : Fin 4) :
        π (K k) = (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) • H k +
          (((ε / 4 * (1 + 2 * ε)⁻¹ : ℝ) : ℂ)) • (1 : B ⧸ I) := by
      dsimp only [K]
      rw [map_add, map_mul, map_mul, hπE, hπT k, ← Complex.coe_smul (ε / 4), map_smul, hπEE,
        Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one, ← map_mul]
      congr 1
      · rw [Algebra.commutes (R := ℂ) _ (H k), mul_assoc, ← map_mul,
          ← Algebra.commutes (R := ℂ) _ (H k)]
        congr 2; exact_mod_cast show (Real.sqrt (1 + 2 * ε))⁻¹ * (Real.sqrt (1 + 2 * ε))⁻¹ =
          (1 + 2 * ε)⁻¹ by rw [← mul_inv_rev, Real.mul_self_sqrt (by positivity)]
      · congr 1; push_cast; ring
    have hsum_gen0 : ∑ k : Fin 4, squareMinGen k = 0 := by
      simp [Fin.sum_univ_four, fourthRootsUnitary]; ring
    have hπψ : π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) =
        (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) • q := by
      change π (∑ k : Fin 4, squareMinGen k • K k) = _
      rw [map_sum]
      have hterm (k : Fin 4) : π (squareMinGen k • K k) =
          (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) • (squareMinGen k • H k) +
            squareMinGen k • ((((ε / 4 * (1 + 2 * ε)⁻¹ : ℝ) : ℂ)) • (1 : B ⧸ I)) := by
        rw [map_smul, hπK k, smul_add_quotient_sq I, smul_comm_quotient_sq I]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hterm1 : (∑ k : Fin 4, (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) • (squareMinGen k • H k)) =
          (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) • q := by
        have hq_eq : ∑ k : Fin 4, squareMinGen k • H k = q := hH_gen
        rw [← hq_eq]
        simp_rw [Algebra.smul_def (R := ℂ) (((1 + 2 * ε)⁻¹ : ℝ) : ℂ), ← Finset.mul_sum]
      have hterm2 : (∑ k : Fin 4, squareMinGen k •
            ((((ε / 4 * (1 + 2 * ε)⁻¹ : ℝ) : ℂ)) • (1 : B ⧸ I))) = 0 := by
        simp_rw [Algebra.smul_def, ← Finset.sum_mul, ← map_sum, hsum_gen0, map_zero, zero_mul]
      rw [hterm1, hterm2, add_zero]
    rw [hπψ]
    have hsub : (((1 + 2 * ε)⁻¹ : ℝ) : ℂ) • q - q =
        (((-(2 * ε / (1 + 2 * ε)) : ℝ) : ℂ)) • q := by
      conv_lhs => rhs; rw [← one_smul_quotient_sq I q]
      rw [← sub_smul_quotient_sq I]
      congr 1
      have hne : (1 + 2 * ε : ℝ) ≠ 0 := by positivity
      exact_mod_cast (show (1 + 2 * ε)⁻¹ - 1 = -(2 * ε / (1 + 2 * ε)) by field_simp [hne]; ring)
    rw [hsub]
    refine (norm_smul_quotient_le_sq I _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
    calc (2 * ε / (1 + 2 * ε)) * ‖q‖
        ≤ (2 * ε) * ‖q‖ := mul_le_mul_of_nonneg_right
            (div_le_self (by positivity) (by linarith)) (norm_nonneg _)
      _ < (2 * ε) * (‖q‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = δ := by dsimp only [ε]; field_simp [show ‖q‖ + 1 ≠ 0 by positivity]
  have happrox : ∀ (F : Finset S) {ε : ℝ}, 0 < ε →
      ∃ ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψ ∧ ψ ⟨1, hS.one_mem⟩ = 1 ∧
        ∀ x ∈ F, ‖π (ψ x) - φ x‖ < ε := by
    intro F ε hε
    have hex (x : S) : ∃ (c₀ c₁ c₂ : ℂ),
        (x : Fin 4 → ℂ) = c₀ • 1 + c₁ • squareMinGen + c₂ • star squareMinGen := by
      obtain ⟨c₀, f₁, f₂, hx⟩ := Submodule.mem_opSysOfTuple_iff_exists_comb.mp x.2
      exact ⟨c₀, f₁ 0, f₂ 0, by simpa using hx⟩
    choose c₀ c₁ c₂ hc using hex
    let weight (x : S) : ℝ := ‖c₁ x‖ + ‖c₂ x‖
    let M : ℝ := (F.sup fun x ↦ ⟨weight x, by positivity⟩ : NNReal) + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨ψ, hψ_ucp, hψ_close⟩ := happrox_gen (div_pos hε hM_pos)
    refine ⟨ψ, hψ_ucp.2, hψ_ucp.1, fun x hx ↦ ?_⟩
    have hM_ge : weight x < M := by
      have hle : weight x ≤ (F.sup fun y ↦ ⟨weight y, by positivity⟩ : NNReal) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y ↦ (⟨weight y, by positivity⟩ : NNReal)) hx)
      linarith
    have hx_eq : x = c₀ x • ⟨1, hS.one_mem⟩ +
        c₁ x • ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ +
        c₂ x • ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩ :=
      Subtype.ext (by simpa using hc x)
    have h1 : π (ψ ⟨1, hS.one_mem⟩) = φ ⟨1, hS.one_mem⟩ := by
      rw [hψ_ucp.map_one, map_one]; exact hφ.map_one.symm
    have hstar : π (ψ ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩) -
        φ ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩ =
        star (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q) := by
      rw [star_sub, ← map_star π]
      exact congrArg₂ (· - ·)
        (congrArg π (hψ_ucp.map_star (Submodule.apply_mem_opSysOfTuple _ 0)))
        (hφ.map_star (Submodule.apply_mem_opSysOfTuple _ 0))
    have hdiff : π (ψ x) - φ x =
        c₁ x • (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q) +
        c₂ x • star (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q) := by
      conv_lhs => rw [hx_eq]
      simp only [map_add]
      rw [show ∀ a₁ a₂ a₃ b₁ b₂ b₃ : B ⧸ I,
            (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) = (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) by intros; abel,
        show π (ψ (c₀ x • ⟨1, hS.one_mem⟩)) - φ (c₀ x • ⟨1, hS.one_mem⟩) = 0 by
          rw [map_smul, map_smul, map_smul, h1, sub_self], zero_add,
        show π (ψ (c₁ x • ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩)) -
            φ (c₁ x • ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) =
            c₁ x • (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q) by
          rw [map_smul, map_smul, map_smul, smul_sub_quotient_sq I],
        show π (ψ (c₂ x • ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩)) -
            φ (c₂ x • ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩) =
            c₂ x • star (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q) by
          rw [map_smul, map_smul, map_smul, ← smul_sub_quotient_sq I, hstar]]
    rw [hdiff]
    calc ‖c₁ x • (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q) +
          c₂ x • star (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q)‖
        ≤ ‖c₁ x • (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q)‖ +
          ‖c₂ x • star (π (ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩) - q)‖ :=
            norm_add_le _ _
      _ ≤ ‖c₁ x‖ * (ε / M) + ‖c₂ x‖ * (ε / M) := add_le_add
            ((norm_smul_quotient_le_sq I _ _).trans
              (mul_le_mul_of_nonneg_left hψ_close.le (norm_nonneg _)))
            ((norm_smul_quotient_le_sq I _ _).trans <| by
              rw [norm_star]; exact mul_le_mul_of_nonneg_left hψ_close.le (norm_nonneg _))
      _ = weight x * (ε / M) := by dsimp only [weight]; ring
      _ < M * (ε / M) := mul_lt_mul_of_pos_right hM_ge (div_pos hε hM_pos)
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  obtain ⟨Ψ, hΨ_cp, hΨ1, hΨ_lift⟩ :=
    Submodule.exists_ucp_lift_of_pointNorm_limit S hS I φ hφ.2 hφ.1 happrox
  exact ⟨Ψ, ⟨hΨ1, hΨ_cp⟩, hΨ_lift⟩

end SquareMinLifting

/-! ### Section 4: Non-OMAX Witness and $\frac{1}{\sqrt{2}}$-Scaling Proposition -/

section NonOMAXAndScaling

private lemma twoByTwo_real_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hdet : b ^ 2 + c ^ 2 ≤ a ^ 2)
    (v₀ v₁ : ℂ) :
    0 ≤ ((a + c : ℝ) : ℂ) * (star v₀ * v₀) + (b : ℂ) * (star v₀ * v₁ + star v₁ * v₀) +
      ((a - c : ℝ) : ℂ) * (star v₁ * v₁) := by
  have h0 : star v₀ * v₀ = ((‖v₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
  have h1 : star v₁ * v₁ = ((‖v₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
  have hcross : star v₀ * v₁ + star v₁ * v₀ = ((2 * (star v₀ * v₁).re : ℝ) : ℂ) := by
    have hs : star v₁ * v₀ = star (star v₀ * v₁) := by simp [mul_comm]
    rw [hs, RCLike.star_def, Complex.add_conj]
  have hcast : ((a + c : ℝ) : ℂ) * (star v₀ * v₀) + (b : ℂ) * (star v₀ * v₁ + star v₁ * v₀) +
      ((a - c : ℝ) : ℂ) * (star v₁ * v₁) =
      (((a + c) * ‖v₀‖ ^ 2 + 2 * b * (star v₀ * v₁).re + (a - c) * ‖v₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [h0, h1, hcross]; push_cast; ring
  rw [hcast, Complex.nonneg_iff]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  have hcs : |(star v₀ * v₁).re| ≤ ‖v₀‖ * ‖v₁‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hbr : -(|b| * (‖v₀‖ * ‖v₁‖)) ≤ b * (star v₀ * v₁).re :=
    (neg_le_neg (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg b))).trans
      (neg_abs_le _)
  have hac : 0 ≤ a + c := by nlinarith [sq_nonneg b, sq_nonneg (a + c)]
  by_cases h0' : a + c = 0
  · have hb0 : b = 0 := by nlinarith
    rw [h0', hb0]; nlinarith [mul_nonneg (by linarith : 0 ≤ a - c) (sq_nonneg ‖v₁‖)]
  · have hac_pos : 0 < a + c := lt_of_le_of_ne hac (Ne.symm h0')
    have hmul : 0 ≤ (a + c) * ((a + c) * ‖v₀‖ ^ 2 + 2 * b * (star v₀ * v₁).re +
        (a - c) * ‖v₁‖ ^ 2) := by
      have hsq := sq_nonneg ((a + c) * ‖v₀‖ - |b| * ‖v₁‖)
      have h2' : (a + c) * (a - c) * ‖v₁‖ ^ 2 ≥ |b| ^ 2 * ‖v₁‖ ^ 2 := by
        rw [sq_abs]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h3' : 2 * (a + c) * (b * (star v₀ * v₁).re) ≥ -2 * (a + c) * (|b| * (‖v₀‖ * ‖v₁‖)) := by
        nlinarith [mul_le_mul_of_nonneg_left hbr hac]
      nlinarith
    nlinarith

/-- **Non-OMAX witness (Li–Poon 2020)**: the minimal noncommutative square operator system
`squareMinOpSys` is not OMAX, witnessed by the unital positive linear map into `M_2(ℂ)` sending
`squareMinRealGen ↦ σ_x` and `squareMinImagGen ↦ σ_z`. -/
theorem not_isOMAX_squareMinOpSys :
    ¬ squareMinOpSys.IsOMAX (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro hOM
  let ψ : squareMinOpSys →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun f ↦
        let α := (f.1 0 + f.1 2) / 2
        let β := (f.1 0 - f.1 1) / 2
        let γ := (f.1 1 - f.1 2) / 2
        CStarMatrix.twoByTwo (α + γ) β β (α - γ)
      map_add' := fun f g ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun c f ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }
  have hψ_pos : ∀ f : squareMinOpSys, 0 ≤ (f : Fin 4 → ℂ) → 0 ≤ ψ f := by
    intro f hf
    have hre (k : Fin 4) : 0 ≤ (f.1 k).re := (Complex.nonneg_iff.mp (hf k)).1
    have hf_real (k : Fin 4) : f.1 k = ((f.1 k).re : ℂ) :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hf k)).2.symm])
    have hsum_re : (f.1 0).re + (f.1 2).re = (f.1 1).re + (f.1 3).re := by
      simpa using congrArg Complex.re ((mem_squareMinOpSys_iff f.1).mp f.2)
    let a : ℝ := ((f.1 0).re + (f.1 2).re) / 2
    let b : ℝ := ((f.1 0).re - (f.1 1).re) / 2
    let c : ℝ := ((f.1 1).re - (f.1 2).re) / 2
    have hα : (f.1 0 + f.1 2) / 2 = (a : ℂ) := by
      rw [hf_real 0, hf_real 2]; dsimp [a]; push_cast; ring
    have hβ : (f.1 0 - f.1 1) / 2 = (b : ℂ) := by
      rw [hf_real 0, hf_real 1]; dsimp [b]; push_cast; ring
    have hγ : (f.1 1 - f.1 2) / 2 = (c : ℂ) := by
      rw [hf_real 1, hf_real 2]; dsimp [c]; push_cast; ring
    have hdet : b ^ 2 + c ^ 2 ≤ a ^ 2 := by
      have h1 : |b| + |c| ≤ a := by
        rcases le_total 0 b with hb0 | hb0 <;> rcases le_total 0 c with hc0 | hc0
        · rw [abs_of_nonneg hb0, abs_of_nonneg hc0]; dsimp [a, b, c]; linarith [hre 2]
        · rw [abs_of_nonneg hb0, abs_of_nonpos hc0]; dsimp [a, b, c]; linarith [hre 1]
        · rw [abs_of_nonpos hb0, abs_of_nonneg hc0]; dsimp [a, b, c]; linarith [hre 3, hsum_re]
        · rw [abs_of_nonpos hb0, abs_of_nonpos hc0]; dsimp [a, b, c]; linarith [hre 0]
      nlinarith [sq_abs b, sq_abs c, abs_nonneg b, abs_nonneg c,
        mul_nonneg (abs_nonneg b) (abs_nonneg c)]
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hval : (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ψ f i j * v j) =
        ((a + c : ℝ) : ℂ) * (star (v 0) * v 0) +
          (b : ℂ) * (star (v 0) * v 1 + star (v 1) * v 0) +
          ((a - c : ℝ) : ℂ) * (star (v 1) * v 1) := by
      simp only [Fin.sum_univ_two, ψ, LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.twoByTwo_apply,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hα, hβ, hγ]; push_cast; ring
    rw [hval]; exact twoByTwo_real_quad_nonneg (by dsimp [a]; linarith [hre 0, hre 2]) hdet _ _
  have hψ_cp := hOM 2 ψ hψ_pos
  -- Witness non-2-positivity via `M = twoByTwo (√2 • 1 + b) a a (√2 • 1 - b) ≥ 0`.
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let m00 : squareMinOpSys :=
    s2 • ⟨1, Submodule.one_mem_opSysOfTuple _⟩ + ⟨squareMinImagGen, squareMinImagGen_mem⟩
  let m01 : squareMinOpSys := ⟨squareMinRealGen, squareMinRealGen_mem⟩
  let m11 : squareMinOpSys :=
    s2 • ⟨1, Submodule.one_mem_opSysOfTuple _⟩ - ⟨squareMinImagGen, squareMinImagGen_mem⟩
  let M : CStarMatrix (Fin 2) (Fin 2) squareMinOpSys := CStarMatrix.twoByTwo m00 m01 m01 m11
  have hM_nn : 0 ≤ M.map squareMinOpSys.subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v k
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hexpand :
        (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * (M.map squareMinOpSys.subtype) i j * v j) k =
        (s2 + squareMinImagGen k) * (star (v 0 k) * v 0 k) +
        squareMinRealGen k * (star (v 0 k) * v 1 k + star (v 1 k) * v 0 k) +
        (s2 - squareMinImagGen k) * (star (v 1 k) * v 1 k) := by
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.star_apply, Fin.sum_univ_two, M, m00, m01, m11,
        CStarMatrix.map_apply, CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, Pi.add_apply]
      change star (v 0 k) * (s2 * 1 + squareMinImagGen k) * v 0 k +
        star (v 0 k) * squareMinRealGen k * v 1 k +
        (star (v 1 k) * squareMinRealGen k * v 0 k +
          star (v 1 k) * (s2 * 1 - squareMinImagGen k) * v 1 k) = _
      ring
    rw [hexpand]
    fin_cases k
    · simpa [squareMinRealGen, squareMinImagGen, s2] using
        twoByTwo_real_quad_nonneg (a := Real.sqrt 2) (b := 1) (c := 1) (by positivity) (by linarith)
          (v 0 0) (v 1 0)
    · simpa [squareMinRealGen, squareMinImagGen, s2] using
        twoByTwo_real_quad_nonneg (a := Real.sqrt 2) (b := -1) (c := 1) (by positivity)
          (by linarith) (v 0 1) (v 1 1)
    · simpa [squareMinRealGen, squareMinImagGen, s2] using
        twoByTwo_real_quad_nonneg (a := Real.sqrt 2) (b := -1) (c := -1) (by positivity)
          (by linarith) (v 0 2) (v 1 2)
    · simpa [squareMinRealGen, squareMinImagGen, s2] using
        twoByTwo_real_quad_nonneg (a := Real.sqrt 2) (b := 1) (c := -1) (by positivity)
          (by linarith) (v 0 3) (v 1 3)
  have hMψ_nn := hψ_cp 2 M hM_nn
  have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
    ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff (M.map ψ)).mpr hMψ_nn)
    (fun p : Fin 2 × Fin 2 ↦ if p = (0, 1) then (1 : ℂ) else if p = (1, 0) then -1 else 0)
  have hψ00 : ψ m00 = CStarMatrix.twoByTwo (s2 + 1) 0 0 (s2 - 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ψ, m00, squareMinImagGen] <;> ring
  have hψ01 : ψ m01 = CStarMatrix.twoByTwo 0 1 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ψ, m01, squareMinRealGen]
  have hψ11 : ψ m11 = CStarMatrix.twoByTwo (s2 - 1) 0 0 (s2 + 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ψ, m11, squareMinImagGen] <;> ring
  have hval : (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        star (if p = (0, 1) then (1 : ℂ) else if p = (1, 0) then -1 else 0) *
          CStarMatrix.blockNonUnitalStarAlgEquiv (M.map ψ) p q *
          (if q = (0, 1) then (1 : ℂ) else if q = (1, 0) then -1 else 0)) =
      ((2 * Real.sqrt 2 - 4 : ℝ) : ℂ) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply, M,
      CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, Prod.mk.injEq, and_false, false_and, and_self, hψ00, hψ01, hψ11,
      star_zero, star_one, star_neg, mul_zero, one_mul, mul_one, neg_mul, mul_neg,
      neg_neg, add_zero, zero_add, s2]
    push_cast; ring
  rw [hval, Complex.nonneg_iff] at hq
  have hre : 0 ≤ 2 * Real.sqrt 2 - 4 := by simpa using hq.1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  nlinarith [Real.sqrt_nonneg 2]

/-- **$\frac{1}{\sqrt{2}}$-scaling proposition (Passer–Shalit–Solel 2018)**: if
`ψ : squareMinOpSys →ₗ[ℂ] B` is a unital positive linear map into any unital $C^*$-algebra `B`,
then the unital linear map `φ : squareMinOpSys →ₗ[ℂ] B` sending
`squareMinGen ↦ (Real.sqrt 2)⁻¹ • ψ squareMinGen` and
`star squareMinGen ↦ (Real.sqrt 2)⁻¹ • ψ (star squareMinGen)` is completely positive. -/
theorem scaled_isUCPOn_squareMinOpSys_of_isUnitalPositiveOn {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ψ : squareMinOpSys →ₗ[ℂ] B)
    (hψ : squareMinOpSys.IsUnitalPositiveOn (Submodule.isOperatorSystem_opSysOfTuple _) ψ) :
    ∃ φ : squareMinOpSys →ₗ[ℂ] B,
      squareMinOpSys.IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _) φ ∧
      φ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ =
        ((Real.sqrt 2)⁻¹ : ℂ) • ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ ∧
      φ ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩ =
        ((Real.sqrt 2)⁻¹ : ℂ) •
          ψ ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩ := by
  let A : B := ψ ⟨squareMinRealGen, squareMinRealGen_mem⟩
  let C : B := ψ ⟨squareMinImagGen, squareMinImagGen_mem⟩
  have hA_sa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff, ← hψ.map_star squareMinRealGen_mem]
    congr 1; apply Subtype.ext; ext k; fin_cases k <;> simp [squareMinRealGen]
  have hC_sa : IsSelfAdjoint C := by
    rw [isSelfAdjoint_iff, ← hψ.map_star squareMinImagGen_mem]
    congr 1; apply Subtype.ext; ext k; fin_cases k <;> simp [squareMinImagGen]
  have hnorm_of_bounds (X : B) (hX : IsSelfAdjoint X) (hle : X ≤ 1) (hge : -1 ≤ X) : ‖X‖ ≤ 1 := by
    have h1 : 1 - X = cfc (fun t : ℝ ↦ 1 - t) X := by
      rw [cfc_sub (fun _ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) X continuousOn_const continuousOn_id,
        cfc_const_one ℝ X, cfc_id' ℝ X hX]
    have h2 : 1 + X = cfc (fun t : ℝ ↦ 1 + t) X := by
      rw [cfc_add X (fun _ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) continuousOn_const continuousOn_id,
        cfc_const_one ℝ X, cfc_id' ℝ X hX]
    have hprod : 0 ≤ (1 - X) * (1 + X) := by
      rw [h1, h2, ← cfc_mul (fun t : ℝ ↦ 1 - t) (fun t : ℝ ↦ 1 + t) X
        (continuousOn_const.sub continuousOn_id) (continuousOn_const.add continuousOn_id)]
      refine cfc_nonneg fun t ht ↦ mul_nonneg ?_ ?_
      · exact (cfc_nonneg_iff _ X).mp (h1 ▸ sub_nonneg.mpr hle) t ht
      · exact (cfc_nonneg_iff _ X).mp
          (h2 ▸ by simpa [add_comm] using neg_le_iff_add_nonneg'.mp hge) t ht
    have hsq : X * X ≤ 1 := sub_nonneg.mp (by convert hprod using 1; noncomm_ring)
    have hnorm_sq : ‖star X * X‖ ≤ 1 := by
      rw [hX.star_eq]
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (by simpa [hX.star_eq] using star_mul_self_nonneg X)).mpr hsq
    rw [CStarRing.norm_star_mul_self] at hnorm_sq; nlinarith [norm_nonneg X]
  have hA_norm : ‖A‖ ≤ 1 := hnorm_of_bounds A hA_sa
    (sub_nonneg.mp <| by
      rw [← hψ.map_one, ← map_sub]; exact hψ.map_nonneg fun k ↦ by
        change 0 ≤ (1 : ℂ) - squareMinRealGen k
        fin_cases k <;> simp [squareMinRealGen] <;> norm_num)
    (neg_le_iff_add_nonneg'.mpr <| by
      rw [add_comm, ← hψ.map_one, ← map_add]; exact hψ.map_nonneg fun k ↦ by
        change 0 ≤ squareMinRealGen k + (1 : ℂ)
        fin_cases k <;> simp [squareMinRealGen] <;> norm_num)
  have hC_norm : ‖C‖ ≤ 1 := hnorm_of_bounds C hC_sa
    (sub_nonneg.mp <| by
      rw [← hψ.map_one, ← map_sub]; exact hψ.map_nonneg fun k ↦ by
        change 0 ≤ (1 : ℂ) - squareMinImagGen k
        fin_cases k <;> simp [squareMinImagGen] <;> norm_num)
    (neg_le_iff_add_nonneg'.mpr <| by
      rw [add_comm, ← hψ.map_one, ← map_add]; exact hψ.map_nonneg fun k ↦ by
        change 0 ≤ squareMinImagGen k + (1 : ℂ)
        fin_cases k <;> simp [squareMinImagGen] <;> norm_num)
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  let y : B := (r : ℂ) • ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩
  have hψgen : ψ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ = A + Complex.I • C := by
    have hsub : (⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ : squareMinOpSys) =
        ⟨squareMinRealGen, squareMinRealGen_mem⟩ +
          Complex.I • ⟨squareMinImagGen, squareMinImagGen_mem⟩ := by
      apply Subtype.ext; ext k
      fin_cases k <;>
        (simp only [squareMinGen_apply, fourthRootsUnitary, squareMinRealGen, squareMinImagGen,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; apply Complex.ext <;> simp)
    rw [hsub, map_add, map_smul]
  have hy_eq : y = (r : ℂ) • (A + Complex.I • C) := by dsimp only [y]; rw [hψgen]
  have hy_star : star y = (r : ℂ) • (A - Complex.I • C) := by
    simp only [hy_eq, star_smul, star_add, hA_sa.star_eq, hC_sa.star_eq, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hy_re : (1 / 2 : ℂ) • (y + star y) = (r : ℂ) • A := by
    rw [hy_star, hy_eq, ← smul_add,
      show (A + Complex.I • C) + (A - Complex.I • C) = (2 : ℂ) • A by rw [two_smul]; abel,
      smul_smul, smul_smul]; congr 1; ring
  have hy_im : (-(1 / 2 : ℂ) * Complex.I) • (y - star y) = (r : ℂ) • C := by
    rw [hy_star, hy_eq, ← smul_sub,
      show (A + Complex.I • C) - (A - Complex.I • C) = (2 * Complex.I) • C by
        rw [mul_smul, two_smul]; abel, smul_smul, smul_smul]
    congr 1; linear_combination -(r : ℂ) * Complex.I_mul_I
  have hy_num : HasNumericalRadiusLeOne (CStarMatrix.twoByTwo 0
      ((1 / 2 : ℂ) • (y + star y) + (-(1 / 2 : ℂ) * Complex.I) • (y - star y))
      ((1 / 2 : ℂ) • (y + star y) - (-(1 / 2 : ℂ) * Complex.I) • (y - star y)) 0) := by
    rw [hy_re, hy_im]
    intro θ
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let zb : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
    let W : B := (1 / 2 : ℂ) • (z • ((r : ℂ) • A + (r : ℂ) • C) + zb • ((r : ℂ) • A - (r : ℂ) • C))
    have hW_eq : W = (r : ℂ) • ((Real.cos θ : ℂ) • A + (Complex.I * (Real.sin θ : ℂ)) • C) := by
      have hzb : zb = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        dsimp only [zb]
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
      have hexp1 : z + zb = 2 * (Real.cos θ : ℂ) := by
        dsimp only [z]; rw [Complex.exp_mul_I, hzb]; push_cast; ring
      have hexp2 : z - zb = 2 * Complex.I * (Real.sin θ : ℂ) := by
        dsimp only [z]; rw [Complex.exp_mul_I, hzb]; push_cast; ring
      dsimp only [W]; simp only [smul_add, smul_sub, smul_smul]
      have hrearr :
          ((1 / 2 : ℂ) * (z * (r : ℂ))) • A + ((1 / 2 : ℂ) * (z * (r : ℂ))) • C +
            (((1 / 2 : ℂ) * (zb * (r : ℂ))) • A - ((1 / 2 : ℂ) * (zb * (r : ℂ))) • C) =
          ((1 / 2 : ℂ) * (r : ℂ) * (z + zb)) • A + ((1 / 2 : ℂ) * (r : ℂ) * (z - zb)) • C := by
        simp only [mul_add, mul_sub, add_smul, sub_smul]
        rw [show (1 / 2 : ℂ) * (z * (r : ℂ)) = (1 / 2 : ℂ) * (r : ℂ) * z by ring,
          show (1 / 2 : ℂ) * (zb * (r : ℂ)) = (1 / 2 : ℂ) * (r : ℂ) * zb by ring]; abel
      rw [hrearr, hexp1, hexp2]; congr 1 <;> (congr 1; ring)
    have hW_norm : ‖W‖ ≤ 1 := by
      rw [hW_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have htri : ‖(Real.cos θ : ℂ) • A + (Complex.I * (Real.sin θ : ℂ)) • C‖ ≤
          |Real.cos θ| + |Real.sin θ| := by
        calc ‖(Real.cos θ : ℂ) • A + (Complex.I * (Real.sin θ : ℂ)) • C‖
            ≤ ‖(Real.cos θ : ℂ) • A‖ + ‖(Complex.I * (Real.sin θ : ℂ)) • C‖ := norm_add_le _ _
          _ = |Real.cos θ| * ‖A‖ + |Real.sin θ| * ‖C‖ := by
              rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |Real.cos θ| * 1 + |Real.sin θ| * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hA_norm (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hC_norm (abs_nonneg _))
          _ = |Real.cos θ| + |Real.sin θ| := by ring
      have hcs : |Real.cos θ| + |Real.sin θ| ≤ Real.sqrt 2 := by
        have hsq : (|Real.cos θ| + |Real.sin θ|) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
          rw [Real.sq_sqrt zero_le_two]
          nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.cos θ), sq_abs (Real.sin θ),
            sq_nonneg (|Real.cos θ| - |Real.sin θ|)]
        nlinarith [Real.sqrt_nonneg 2, abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
      calc r * ‖(Real.cos θ : ℂ) • A + (Complex.I * (Real.sin θ : ℂ)) • C‖
          ≤ r * Real.sqrt 2 := mul_le_mul_of_nonneg_left (htri.trans hcs) hr_pos.le
        _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [← sub_nonneg]
    have hmat : (1 : CStarMatrix (Fin 2) (Fin 2) B) -
        (1 / 2 : ℂ) • (z • CStarMatrix.twoByTwo 0 ((r : ℂ) • A + (r : ℂ) • C)
            ((r : ℂ) • A - (r : ℂ) • C) 0 +
          zb • star (CStarMatrix.twoByTwo 0 ((r : ℂ) • A + (r : ℂ) • C)
            ((r : ℂ) • A - (r : ℂ) • C) 0)) =
        CStarMatrix.twoByTwo 1 (-W) (star (-W)) 1 := by
      have hstar_AC1 : star ((r : ℂ) • A + (r : ℂ) • C) = (r : ℂ) • A + (r : ℂ) • C := by
        simp [star_add, star_smul, hA_sa.star_eq, hC_sa.star_eq]
      have hstar_AC2 : star ((r : ℂ) • A - (r : ℂ) • C) = (r : ℂ) • A - (r : ℂ) • C := by
        simp [star_sub, star_smul, hA_sa.star_eq, hC_sa.star_eq]
      have hstar_z : star z = zb := by
        rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg]
      have hstar_zb : star zb = z := by rw [← hstar_z, star_star]
      refine CStarMatrix.ext fun i j ↦ ?_
      match i, j with
      | 0, 0 => simp
      | 0, 1 =>
        simp only [CStarMatrix.sub_apply, CStarMatrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
          zero_sub, CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.star_twoByTwo,
          CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
          hstar_AC2, W]
      | 1, 0 =>
        simp only [CStarMatrix.sub_apply, CStarMatrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
          zero_sub, CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.star_twoByTwo,
          CStarMatrix.twoByTwo_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
          hstar_AC1, star_neg, W, star_smul, star_add, hstar_z, hstar_zb,
          show star (1 / 2 : ℂ) = 1 / 2 by norm_num, hstar_AC2]
        rw [add_comm]
      | 1, 1 => simp
    rw [hmat, CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one, norm_neg]
    exact hW_norm
  let φ : squareMinOpSys →ₗ[ℂ] B :=
    { toFun := fun f ↦ ((f.1 0 + f.1 2) / 2) • (1 : B) + ((f.1 0 - f.1 1) / 2 * (r : ℂ)) • A +
        ((f.1 1 - f.1 2) / 2 * (r : ℂ)) • C
      map_add' := fun f g ↦ by
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [show (f.1 0 + g.1 0 + (f.1 2 + g.1 2)) / 2 =
              (f.1 0 + f.1 2) / 2 + (g.1 0 + g.1 2) / 2 by ring,
          show (f.1 0 + g.1 0 - (f.1 1 + g.1 1)) / 2 * (r : ℂ) =
              (f.1 0 - f.1 1) / 2 * (r : ℂ) + (g.1 0 - g.1 1) / 2 * (r : ℂ) by ring,
          show (f.1 1 + g.1 1 - (f.1 2 + g.1 2)) / 2 * (r : ℂ) =
              (f.1 1 - f.1 2) / 2 * (r : ℂ) + (g.1 1 - g.1 2) / 2 * (r : ℂ) by ring,
          add_smul, add_smul, add_smul]; abel
      map_smul' := fun c f ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> (congr 1; ring) }
  have hφ1 : φ ⟨1, Submodule.one_mem_opSysOfTuple _⟩ = 1 := by
    change ((1 + 1 : ℂ) / 2) • (1 : B) + ((1 - 1 : ℂ) / 2 * (r : ℂ)) • A +
      ((1 - 1 : ℂ) / 2 * (r : ℂ)) • C = 1; norm_num
  have hφ_gen : φ ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ = y := by
    obtain ⟨g0, g1, g2, -⟩ := squareMinGen_vals
    change ((squareMinGen 0 + squareMinGen 2) / 2) • (1 : B) +
      ((squareMinGen 0 - squareMinGen 1) / 2 * (r : ℂ)) • A +
      ((squareMinGen 1 - squareMinGen 2) / 2 * (r : ℂ)) • C = y
    rw [g0, g1, g2, hy_eq, smul_add, smul_smul,
      show ((1 + Complex.I) + (-1 - Complex.I)) / 2 = 0 by ring,
      show ((1 + Complex.I) - (-1 + Complex.I)) / 2 * (r : ℂ) = (r : ℂ) by ring,
      show ((-1 + Complex.I) - (-1 - Complex.I)) / 2 * (r : ℂ) = (r : ℂ) * Complex.I by ring,
      zero_smul, zero_add]
  have hφ_sgen : φ ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩ = star y := by
    obtain ⟨s0, s1, s2, -⟩ := star_squareMinGen_vals
    change ((star squareMinGen 0 + star squareMinGen 2) / 2) • (1 : B) +
      ((star squareMinGen 0 - star squareMinGen 1) / 2 * (r : ℂ)) • A +
      ((star squareMinGen 1 - star squareMinGen 2) / 2 * (r : ℂ)) • C = star y
    rw [s0, s1, s2, hy_star, smul_sub, smul_smul,
      show ((1 - Complex.I) + (-1 + Complex.I)) / 2 = 0 by ring,
      show ((1 - Complex.I) - (-1 - Complex.I)) / 2 * (r : ℂ) = (r : ℂ) by ring,
      show ((-1 - Complex.I) - (-1 + Complex.I)) / 2 * (r : ℂ) = -((r : ℂ) * Complex.I) by ring,
      zero_smul, zero_add, neg_smul, sub_eq_add_neg]
  have hφ_cp : PaperLib.Submodule.IsCompletelyPositiveOn squareMinOpSys φ := by
    intro k M hM
    have happrox (m : ℕ) :
        0 ≤ M.map φ + ((1 / (m + 1 : ℝ) : ℝ) : ℂ) •
          M.map (fun f : squareMinOpSys ↦ ((f.1 0 + f.1 2) / 2) • (1 : B)) := by
      obtain ⟨H, hH_nn, hH_sum, hH_gen⟩ := exists_four_pos_of_hasNumericalRadiusLeOne_eps hy_num
        (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))
      convert isCompletelyPositiveOn_cpOfFourPos H hH_nn k M hM using 1
      ext i j
      rw [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.map_apply,
        CStarMatrix.map_apply, CStarMatrix.map_apply]
      let f := M i j
      have hf_eq : f = ((f.1 0 + f.1 2) / 2) • ⟨1, Submodule.one_mem_opSysOfTuple _⟩ +
          ((f.1 0 - f.1 1) / 2) • ⟨squareMinRealGen, squareMinRealGen_mem⟩ +
          ((f.1 1 - f.1 2) / 2) • ⟨squareMinImagGen, squareMinImagGen_mem⟩ := by
        apply Subtype.ext; ext l
        have hsum := (mem_squareMinOpSys_iff f.1).mp f.2
        simp only [Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one]
        fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, squareMinRealGen,
          squareMinImagGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · ring
        · ring
        · ring
        · linear_combination -hsum
      have hcp1 : cpOfFourPos H ⟨1, Submodule.one_mem_opSysOfTuple _⟩ =
          ((1 + 1 / (m + 1 : ℝ) : ℝ) : ℂ) • (1 : B) := by
        change ∑ l : Fin 4, (1 : ℂ) • H l = _
        rw [Algebra.algebraMap_eq_smul_one] at hH_sum; simpa using hH_sum
      have hcp_gen : cpOfFourPos H ⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ = y :=
        hH_gen
      have hcp_sgen : cpOfFourPos H
          ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩ = star y := by
        change ∑ l : Fin 4, star (squareMinGen l) • H l = star y
        rw [← hH_gen, star_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [star_smul, (hH_nn l).isSelfAdjoint.star_eq]
      have hcp_real : cpOfFourPos H ⟨squareMinRealGen, squareMinRealGen_mem⟩ = (r : ℂ) • A := by
        rw [show (⟨squareMinRealGen, squareMinRealGen_mem⟩ : squareMinOpSys) =
            (1 / 2 : ℂ) • (⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ +
              ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩) from
          Subtype.ext squareMinRealGen_eq, map_smul, map_add, hcp_gen, hcp_sgen, hy_re]
      have hcp_imag : cpOfFourPos H ⟨squareMinImagGen, squareMinImagGen_mem⟩ = (r : ℂ) • C := by
        rw [show (⟨squareMinImagGen, squareMinImagGen_mem⟩ : squareMinOpSys) =
            (-(1 / 2 : ℂ) * Complex.I) • (⟨squareMinGen, Submodule.apply_mem_opSysOfTuple _ 0⟩ -
              ⟨star squareMinGen, Submodule.star_apply_mem_opSysOfTuple _ 0⟩) from
          Subtype.ext squareMinImagGen_eq, map_smul, map_sub, hcp_gen, hcp_sgen, hy_im]
      change (((f.1 0 + f.1 2) / 2) • (1 : B) + ((f.1 0 - f.1 1) / 2 * (r : ℂ)) • A +
          ((f.1 1 - f.1 2) / 2 * (r : ℂ)) • C) +
          ((1 / (m + 1 : ℝ) : ℝ) : ℂ) • (((f.1 0 + f.1 2) / 2) • (1 : B)) = cpOfFourPos H f
      conv_rhs => rw [hf_eq]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hcp1, hcp_real, hcp_imag,
        smul_smul, smul_smul, smul_smul, smul_smul]
      push_cast; rw [mul_add, mul_one, add_smul, mul_comm ((1 / ((m : ℂ) + 1)))]; abel
    have hlim : Filter.Tendsto (fun m : ℕ ↦ M.map φ + ((1 / (m + 1 : ℝ) : ℝ) : ℂ) •
          M.map (fun f : squareMinOpSys ↦ ((f.1 0 + f.1 2) / 2) • (1 : B)))
        Filter.atTop (𝓝 (M.map φ)) := by
      have h0 : Filter.Tendsto (fun m : ℕ ↦ ((1 / (m + 1 : ℝ) : ℝ) : ℂ)) Filter.atTop (𝓝 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := M.map φ)).add (h0.smul (tendsto_const_nhds (x :=
        M.map (fun f : squareMinOpSys ↦ ((f.1 0 + f.1 2) / 2) • (1 : B)))))
    exact isClosed_Ici.mem_of_tendsto hlim (Filter.Eventually.of_forall happrox)
  refine ⟨φ, ⟨hφ1, hφ_cp⟩, ?_, ?_⟩
  · rw [hφ_gen]; dsimp only [y, r]; rw [Complex.ofReal_inv]
  · rw [hφ_sgen, hψ.map_star (Submodule.apply_mem_opSysOfTuple _ 0)]
    dsimp only [y, r]; rw [star_smul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]

end NonOMAXAndScaling

end PaperLib.OperatorSpace

end
