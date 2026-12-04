/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.ModularForms.Gamma0Eisenstein
import TauCeti.Algebra.Module.ZLattice.RootLattice
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.SqrtTwoCubic

/-!
# Jacobi and Lomadze Representation-Number Formulas via Lattice Theta Series

This module establishes, using standard Lean axioms, the classical divisor-sum formulas for
representations of a positive integer by the four- and eight-square quadratic forms (Jacobi's `r₄`
and `r₈` theorems) and by sums of two and four copies of the `A₂` binary quadratic form
`x² + x y + y²` (Lomadze's `s₄` and `s₈` theorems), by identifying the corresponding even-lattice
theta series with explicit Eisenstein series on `Γ₀(4)` and `Γ₀(3)` via the Sturm bound.

## Main definitions

- `ModularForm.sumFourSqCount`: representation count `r₄(n)` as a sum of four integer squares.
- `ModularForm.sumEightSqCount`: representation count `r₈(n)` as a sum of eight integer squares.
- `ModularForm.sumTwoA2Count`: representation count `s₄(n)` by two copies of `x² + x y + y²`.
- `ModularForm.sumFourA2Count`: representation count `s₈(n)` by four copies of `x² + x y + y²`.

## Main results

- `ModularForm.sumFourSqCount_zero`, `ModularForm.sumEightSqCount_zero`,
  `ModularForm.sumTwoA2Count_zero`, `ModularForm.sumFourA2Count_zero`: zero-value counts equal `1`.
- `ModularForm.sumFourSqCount_eq`: Jacobi's four-square formula
  `r₄(n) = 8 σ₁(n) - 32 [4 ∣ n] σ₁(n / 4)` for `n ≠ 0`.
- `ModularForm.sumEightSqCount_eq`: Jacobi's eight-square formula
  `r₈(n) = 16 σ₃(n) - 32 [2 ∣ n] σ₃(n / 2) + 256 [4 ∣ n] σ₃(n / 4)` for `n ≠ 0`.
- `ModularForm.sumTwoA2Count_eq`: Lomadze's `s₄` formula
  `s₄(n) = 12 σ₁(n) - 36 [3 ∣ n] σ₁(n / 3)` for `n ≠ 0`.
- `ModularForm.sumFourA2Count_eq`: Lomadze's `s₈` formula
  `s₈(n) = 24 σ₃(n) + 216 [3 ∣ n] σ₃(n / 3)` for `n ≠ 0`.

## References

- G. H. Hardy and E. M. Wright (2008), *An Introduction to the Theory of Numbers* (6th ed.),
  Oxford University Press, Ch. 20.
- T. Miyake (1989), *Modular Forms*, Springer, Ch. 4 (`doi:10.1007/3-540-29593-3`).
- D. Zagier (2008), *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular
  Forms*, Springer, pp. 1–103 (`doi:10.1007/978-3-540-74119-0_1`).
-/

public noncomputable section

open Complex CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm TauCeti UpperHalfPlane
open TauCeti.EisensteinSeries
open scoped ArithmeticFunction.sigma Pointwise RealInnerProductSpace

namespace ModularForm

/-- Number of representations of `n` as a sum of four squares of integers, `r₄(n)`. -/
def sumFourSqCount (n : ℕ) : ℕ :=
  Set.ncard {x : Fin 4 → ℤ | ∑ i, (x i) ^ 2 = (n : ℤ)}

/-- Number of representations of `n` as a sum of eight squares of integers, `r₈(n)`. -/
def sumEightSqCount (n : ℕ) : ℕ :=
  Set.ncard {x : Fin 8 → ℤ | ∑ i, (x i) ^ 2 = (n : ℤ)}

/-- Number of representations of `n` by two copies of `x² + x y + y²`, `s₄(n)`. -/
def sumTwoA2Count (n : ℕ) : ℕ :=
  Set.ncard {x : Fin 2 → ℤ × ℤ | ∑ i, ((x i).1 ^ 2 + (x i).1 * (x i).2 + (x i).2 ^ 2) = (n : ℤ)}

/-- Number of representations of `n` by four copies of `x² + x y + y²`, `s₈(n)`. -/
def sumFourA2Count (n : ℕ) : ℕ :=
  Set.ncard {x : Fin 4 → ℤ × ℤ | ∑ i, ((x i).1 ^ 2 + (x i).1 * (x i).2 + (x i).2 ^ 2) = (n : ℤ)}

private lemma sum_sq_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℤ) :
    ∑ i, (x i) ^ 2 = ((0 : ℕ) : ℤ) ↔ x = 0 := by
  rw [Nat.cast_zero, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  simp [funext_iff]

@[simp]
theorem sumFourSqCount_zero : sumFourSqCount 0 = 1 := by
  rw [sumFourSqCount, show {x : Fin 4 → ℤ | ∑ i, (x i) ^ 2 = ((0 : ℕ) : ℤ)} = {0} from
    Set.ext fun x ↦ sum_sq_eq_zero_iff x, Set.ncard_singleton]

@[simp]
theorem sumEightSqCount_zero : sumEightSqCount 0 = 1 := by
  rw [sumEightSqCount, show {x : Fin 8 → ℤ | ∑ i, (x i) ^ 2 = ((0 : ℕ) : ℤ)} = {0} from
    Set.ext fun x ↦ sum_sq_eq_zero_iff x, Set.ncard_singleton]

private lemma a2Quad_nonneg (p : ℤ × ℤ) : 0 ≤ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]

private lemma a2Quad_eq_zero_iff (p : ℤ × ℤ) : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h1 : (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 = 0 := by linarith
  have hp2 : p.2 = 0 := by nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]
  rw [hp2, mul_zero, add_zero, zero_pow two_ne_zero, add_zero] at h
  exact Prod.ext (sq_eq_zero_iff.mp h) hp2

private lemma sum_a2Quad_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℤ × ℤ) :
    ∑ i, ((x i).1 ^ 2 + (x i).1 * (x i).2 + (x i).2 ^ 2) = ((0 : ℕ) : ℤ) ↔ x = 0 := by
  rw [Nat.cast_zero, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ a2Quad_nonneg (x i))]
  simp [a2Quad_eq_zero_iff, funext_iff]

@[simp]
theorem sumTwoA2Count_zero : sumTwoA2Count 0 = 1 := by
  rw [sumTwoA2Count, show {x : Fin 2 → ℤ × ℤ |
      ∑ i, ((x i).1 ^ 2 + (x i).1 * (x i).2 + (x i).2 ^ 2) = ((0 : ℕ) : ℤ)} = {0} from
    Set.ext fun x ↦ sum_a2Quad_eq_zero_iff x, Set.ncard_singleton]

@[simp]
theorem sumFourA2Count_zero : sumFourA2Count 0 = 1 := by
  rw [sumFourA2Count, show {x : Fin 4 → ℤ × ℤ |
      ∑ i, ((x i).1 ^ 2 + (x i).1 * (x i).2 + (x i).2 ^ 2) = ((0 : ℕ) : ℤ)} = {0} from
    Set.ext fun x ↦ sum_a2Quad_eq_zero_iff x, Set.ncard_singleton]

private noncomputable def thetaGamma0Form {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {k N : ℕ} [NeZero N]
    (hL : ZLattice.IsEven L) (hk : Module.finrank ℝ E = 2 * k) (hN : ZLattice.level L = N)
    (hsq : IsSquare (ZLattice.signedDiscr L)) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) k :=
  have hk_even : Even (Module.finrank ℝ E) := ⟨k, by omega⟩
  let f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
    ModularForm.mcast rfl (ZLattice.thetaFormOfLevel hL hk) (by rw [hN])
  have hf_char : f ∈ modFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ) := by
    have h0 := ZLattice.thetaFormOfLevel_mem_modFormCharSpace hL hk
    rw [hL.thetaCharacter_eq_one_of_isSquare hk_even hsq] at h0
    have h1 : MulChar.equivToUnitHom (1 : DirichletCharacter ℂ (ZLattice.level L)) = 1 := by
      ext u; simp
    rw [h1, TauCeti.mem_modFormCharSpace_one_iff] at h0
    rw [TauCeti.mem_modFormCharSpace_one_iff]
    rintro g hg
    have hg' : g ∈ (Gamma0 (ZLattice.level L)).map (mapGL ℝ) := hN ▸ hg
    have hcoe : ⇑f = ⇑(ZLattice.thetaFormOfLevel hL hk) := rfl
    rw [hcoe]
    exact h0 g hg'
  TauCeti.modFormCharSpaceOneEquiv N k ⟨f, hf_char⟩

private lemma qExpansion_coeff_thetaGamma0Form {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {k N : ℕ} [NeZero N]
    (hL : ZLattice.IsEven L) (hk : Module.finrank ℝ E = 2 * k) (hN : ZLattice.level L = N)
    (hsq : IsSquare (ZLattice.signedDiscr L)) (m : ℕ) :
    (qExpansion 1 (thetaGamma0Form hL hk hN hsq)).coeff m =
      (ZLattice.representationNumber L (2 * m) : ℂ) := by
  have hcoe : ⇑(thetaGamma0Form hL hk hN hsq) = ⇑(ZLattice.thetaFormOfLevel hL hk) := by
    ext z
    simp [thetaGamma0Form, TauCeti.coe_modFormCharSpaceOneEquiv_apply, ModularForm.coe_mcast,
      ZLattice.coe_thetaFormOfLevel]
  have hq : qExpansion 1 (thetaGamma0Form hL hk hN hsq) =
      qExpansion 1 (ZLattice.thetaFormOfLevel hL hk) := by
    ext i; rw [qExpansion_coeff, qExpansion_coeff, hcoe]
  rw [hq, ZLattice.qExpansion_thetaFormOfLevel_coeff hL hk m]

private lemma nat_cast_int_eq_of_thetaGamma0Form_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {k N : ℕ} [NeZero N]
    (hL : ZLattice.IsEven L) (hk : Module.finrank ℝ E = 2 * k) (hN : ZLattice.level L = N)
    (hsq : IsSquare (ZLattice.signedDiscr L))
    {G : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hθ : thetaGamma0Form hL hk hN hsq = G) {n count : ℕ} {rhs : ℤ}
    (hrep : ZLattice.representationNumber L (2 * n) = count)
    (hG : (qExpansion 1 G).coeff n = (rhs : ℂ)) :
    (count : ℤ) = rhs := by
  have hcoeff := congrArg (fun f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k ↦
    (qExpansion 1 f).coeff n) hθ
  rw [qExpansion_coeff_thetaGamma0Form, hrep, hG, ← Int.cast_natCast (count : ℕ)] at hcoeff
  exact Int.cast_injective hcoeff

private lemma representationNumber_eq_ncard_of_equiv {E T : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (e : L ≃ T) (Q : T → ℤ)
    (hQ : ∀ v : L, ‖(v : E)‖ ^ 2 = 2 * (Q (e v) : ℝ)) (m : ℕ) :
    ZLattice.representationNumber L (2 * m) = Set.ncard {x : T | Q x = (m : ℤ)} := by
  rw [ZLattice.representationNumber_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun v ↦ ⟨e ⟨v.1, (ZLattice.mem_shell.mp v.2).1⟩, by
        have h1 := (hQ ⟨v.1, (ZLattice.mem_shell.mp v.2).1⟩).symm.trans
          (ZLattice.mem_shell.mp v.2).2
        exact_mod_cast mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) h1⟩
      invFun := fun x ↦ ⟨(e.symm x.1 : E), ZLattice.mem_shell.mpr ⟨(e.symm x.1).2, by
        rw [hQ, Equiv.apply_symm_apply, x.2]; norm_cast⟩⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }

private noncomputable def finDoubleSplitEquiv (k : ℕ) (α : Type*) :
    (Fin k → α) × (Fin k → α) ≃ (Fin (k + k) → α) where
  toFun p i := if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by omega⟩
  invFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun j ↦ x ⟨j.val + k, by omega⟩)
  left_inv p := by ext i <;> simp
  right_inv x := by
    ext i
    by_cases h : i.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg x (Fin.ext (show i.val - k + k = i.val by omega))

private noncomputable def orthSumDoubleEquiv {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) {k : ℕ} {α : Type*} (e : L ≃ (Fin k → α)) :
    ZLattice.orthSum L L ≃ (Fin (k + k) → α) :=
  (ZLattice.orthSumEquivProd L L).toEquiv.trans ((e.prodCongr e).trans (finDoubleSplitEquiv k α))

private lemma norm_sq_orthSum_double {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    {k : ℕ} {α : Type*} (e : L ≃ (Fin k → α)) (q : α → ℤ)
    (hQ : ∀ v : L, ‖(v : E)‖ ^ 2 = 2 * ((∑ i, q (e v i) : ℤ) : ℝ))
    (v : ZLattice.orthSum L L) :
    ‖(v : WithLp 2 (E × E))‖ ^ 2 =
      2 * ((∑ i, q (orthSumDoubleEquiv L e v i) : ℤ) : ℝ) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hf := hQ (ZLattice.orthSumEquivProd L L v).1
  have hs := hQ (ZLattice.orthSumEquivProd L L v).2
  rw [ZLattice.coe_orthSumEquivProd_apply_fst] at hf
  rw [ZLattice.coe_orthSumEquivProd_apply_snd] at hs
  rw [hf, hs]
  have hsum : ∑ i : Fin (k + k), q (orthSumDoubleEquiv L e v i) =
      (∑ i : Fin k, q (e (ZLattice.orthSumEquivProd L L v).1 i)) +
      (∑ i : Fin k, q (e (ZLattice.orthSumEquivProd L L v).2 i)) := by
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · change q (finDoubleSplitEquiv k α (e (ZLattice.orthSumEquivProd L L v).1,
        e (ZLattice.orthSumEquivProd L L v).2) (Fin.castAdd k i)) = _
      simp [finDoubleSplitEquiv]
    · change q (finDoubleSplitEquiv k α (e (ZLattice.orthSumEquivProd L L v).1,
        e (ZLattice.orthSumEquivProd L L v).2) (Fin.natAdd k i)) = _
      simp [finDoubleSplitEquiv]
  rw [hsum]; push_cast; ring

private noncomputable def latticeFourSq : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  √(2 : ℝ) • Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 4) ℝ))

private instance instNeZeroSqrtTwo : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

private instance instDiscreteTopologyLatticeFourSq : DiscreteTopology ↥latticeFourSq := by
  unfold latticeFourSq; infer_instance

private instance instIsZLatticeLatticeFourSq : IsZLattice ℝ latticeFourSq := by
  unfold latticeFourSq; infer_instance

private lemma isEven_latticeFourSq : ZLattice.IsEven latticeFourSq :=
  ZLattice.isEven_sqrt_two_smul_span_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ)

private lemma level_latticeFourSq : ZLattice.level latticeFourSq = 4 := by
  simpa [latticeFourSq] using
    ZLattice.level_sqrt_smul_span_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ) (m := 2)

private lemma signedDiscr_latticeFourSq_isSquare :
    IsSquare (ZLattice.signedDiscr latticeFourSq) := by
  rw [latticeFourSq, show √(2 : ℝ) = √((2 : ℕ) : ℝ) by norm_cast,
    ZLattice.signedDiscr_sqrt_smul_span_orthonormalBasis _]
  exact ⟨4, by norm_num⟩

private noncomputable def latticeFourSqBasis : Module.Basis (Fin 4) ℤ latticeFourSq :=
  ZLattice.basisSmul (ZLattice.basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ))
    (NeZero.ne √(2 : ℝ))

private noncomputable def latticeFourSqEquiv : latticeFourSq ≃ (Fin 4 → ℤ) :=
  latticeFourSqBasis.equivFun.toEquiv

private lemma norm_sq_latticeFourSq (v : latticeFourSq) :
    ‖(v : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 2 * ((∑ i, (latticeFourSqEquiv v i) ^ 2 : ℤ) : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hv : (v : EuclideanSpace ℝ (Fin 4)) =
      ∑ i : Fin 4, ((latticeFourSqEquiv v i : ℤ) : ℝ) • (√(2 : ℝ) • b i) := by
    conv_lhs => rw [← latticeFourSqBasis.sum_repr v, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul]
    have hBi : (latticeFourSqBasis i : EuclideanSpace ℝ (Fin 4)) = √(2 : ℝ) • b i := by
      change ((ZLattice.basisSmul (ZLattice.basisSpanOrthonormalBasis b)
        (NeZero.ne √(2 : ℝ)) i : ↥(√(2 : ℝ) • Submodule.span ℤ (Set.range b))) :
          EuclideanSpace ℝ (Fin 4)) = √(2 : ℝ) • b i
      rw [ZLattice.coe_basisSmul_apply, ZLattice.coe_basisSpanOrthonormalBasis_apply]
    rw [hBi, Int.cast_smul_eq_zsmul]; rfl
  rw [hv]
  have hsum : (∑ i : Fin 4, ((latticeFourSqEquiv v i : ℤ) : ℝ) • (√(2 : ℝ) • b i)) =
      √(2 : ℝ) • ∑ i : Fin 4, ((latticeFourSqEquiv v i : ℤ) : ℝ) • b i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [hsum, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt zero_le_two]
  have hn := b.orthonormal.orthogonalFamily.norm_sum
    (fun i ↦ ((latticeFourSqEquiv v i : ℤ) : ℝ)) Finset.univ
  simp only [LinearIsometry.toSpanSingleton_apply] at hn
  rw [hn]; push_cast; simp [Real.norm_eq_abs, sq_abs]

private lemma representationNumber_latticeFourSq (m : ℕ) :
    ZLattice.representationNumber latticeFourSq (2 * m) = sumFourSqCount m :=
  representationNumber_eq_ncard_of_equiv latticeFourSq latticeFourSqEquiv
    (fun x ↦ ∑ i, (x i) ^ 2) norm_sq_latticeFourSq m

private lemma sumFourSqCount_one : sumFourSqCount 1 = 8 := by
  rw [sumFourSqCount, ← Nat.card_coe_set_eq]
  have hmem_single : ∀ (i₀ : Fin 4) (s : Bool),
      ∑ i : Fin 4,
        (Pi.single (M := fun _ : Fin 4 ↦ ℤ) i₀ (if s then (1 : ℤ) else -1) i) ^ 2 =
          ((1 : ℕ) : ℤ) :=
    fun i₀ s ↦ by
      rw [Finset.sum_eq_single i₀]
      · cases s <;> simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
  have hex_unique : ∀ x : Fin 4 → ℤ, ∑ i, (x i) ^ 2 = ((1 : ℕ) : ℤ) →
      ∃ i : Fin 4, (x i) ^ 2 = 1 := fun x hx ↦ by
    by_contra! hne
    have h0 : ∀ i, (x i) ^ 2 = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      have hnonneg := sq_nonneg (x i); have hne' := hne i; omega
    simp [h0] at hx
  let e : {x : Fin 4 → ℤ | ∑ i, (x i) ^ 2 = ((1 : ℕ) : ℤ)} ≃ Fin 4 × Bool :=
    { toFun := fun ⟨x, hx⟩ ↦ (Classical.choose (hex_unique x hx),
        decide (x (Classical.choose (hex_unique x hx)) = 1))
      invFun := fun ⟨i₀, s⟩ ↦
        ⟨Pi.single (M := fun _ : Fin 4 ↦ ℤ) i₀ (if s then (1 : ℤ) else -1), hmem_single i₀ s⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext j
        set i₀ := Classical.choose (hex_unique x hx)
        have hi₀ : (x i₀) ^ 2 = 1 := Classical.choose_spec (hex_unique x hx)
        have hzero : ∀ k ≠ i₀, x k = 0 := fun k hk ↦ by
          have hsum : (x i₀) ^ 2 + (x k) ^ 2 ≤ ∑ j : Fin 4, (x j) ^ 2 := by
            have := Finset.add_sum_erase Finset.univ (fun j ↦ (x j) ^ 2) (Finset.mem_univ i₀)
            have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
              (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
            linarith
          rw [hx, Nat.cast_one, hi₀] at hsum; nlinarith [sq_nonneg (x k)]
        change Pi.single (M := fun _ : Fin 4 ↦ ℤ) i₀
          (if decide (x i₀ = 1) then (1 : ℤ) else -1) j = x j
        by_cases hj : j = i₀
        · subst hj; rw [Pi.single_eq_same]
          rcases sq_eq_one_iff.mp hi₀ with h1 | h1 <;> simp [h1]
        · rw [Pi.single_eq_of_ne hj, hzero j hj]
      right_inv := fun ⟨i₀, s⟩ ↦ by
        have h1 : ∀ i,
            (Pi.single (M := fun _ : Fin 4 ↦ ℤ) i₀ (if s then (1 : ℤ) else -1) i) ^ 2 =
              if i = i₀ then (1 : ℤ) else 0 := fun i ↦ by
          by_cases h : i = i₀
          · subst h; cases s <;> simp
          · rw [Pi.single_eq_of_ne h]; simp [h]
        have hpick : Classical.choose (hex_unique _ (hmem_single i₀ s)) = i₀ := by
          by_contra hne
          have hs := Classical.choose_spec (hex_unique _ (hmem_single i₀ s))
          rw [h1] at hs
          exact hne (by simpa using hs)
        dsimp only
        rw [hpick]
        cases s <;> simp [Pi.single_eq_same] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]

/-- **Jacobi's four-square theorem**: for `n ≠ 0`, `r₄(n) = 8 σ₁(n) - 32 [4 ∣ n] σ₁(n / 4)`. -/
theorem sumFourSqCount_eq {n : ℕ} (hn : n ≠ 0) :
    (sumFourSqCount n : ℤ) = 8 * (σ 1 n : ℤ) - 32 * if 4 ∣ n then (σ 1 (n / 4) : ℤ) else 0 := by
  let Θ₄ : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 :=
    thetaGamma0Form isEven_latticeFourSq (by simp) level_latticeFourSq
      signedDiscr_latticeFourSq_isSquare
  let G₄ : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 := (-1 / 3 : ℂ) • correctedE2 4
  have hG4 (m : ℕ) : (qExpansion 1 G₄).coeff m =
      (-1 / 3 : ℂ) * (qExpansion 1 (correctedE2 4)).coeff m := by
    rw [← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma0_map 4)]
    simp [G₄]
  have hθ : Θ₄ = G₄ := by
    refine eq_of_qExpansion_Gamma0_sturm fun i hi ↦ ?_
    have hidx : (Gamma0 4).index = 6 := by
      simpa using CongruenceSubgroup.Gamma0_prime_power_index 2 Nat.prime_two 2 (by norm_num)
    rw [hidx] at hi; have hi_le : i ≤ 1 := by omega
    rw [qExpansion_coeff_thetaGamma0Form, representationNumber_latticeFourSq, hG4,
      qExpansion_coeff_correctedE2]
    interval_cases i
    · rw [sumFourSqCount_zero]; norm_num
    · rw [sumFourSqCount_one, ArithmeticFunction.sigma_one]; norm_num
  refine nat_cast_int_eq_of_thetaGamma0Form_eq _ _ _ _ hθ (representationNumber_latticeFourSq n) ?_
  rw [hG4, qExpansion_coeff_correctedE2, ite_eq_right hn]
  split_ifs <;> push_cast <;> ring

private noncomputable def latticeEightSq :
    Submodule ℤ (WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :=
  ZLattice.orthSum latticeFourSq latticeFourSq

private instance instDiscreteTopologyLatticeEightSq : DiscreteTopology ↥latticeEightSq := by
  unfold latticeEightSq; infer_instance

private instance instIsZLatticeLatticeEightSq : IsZLattice ℝ latticeEightSq := by
  unfold latticeEightSq; infer_instance

private lemma representationNumber_latticeEightSq (m : ℕ) :
    ZLattice.representationNumber latticeEightSq (2 * m) = sumEightSqCount m :=
  representationNumber_eq_ncard_of_equiv latticeEightSq
    (orthSumDoubleEquiv latticeFourSq latticeFourSqEquiv)
    (fun x ↦ ∑ i, (x i) ^ 2)
    (norm_sq_orthSum_double latticeFourSq latticeFourSqEquiv (· ^ 2) norm_sq_latticeFourSq) m

private lemma sumEightSqCount_eq_conv (m : ℕ) :
    sumEightSqCount m = ∑ i ∈ Finset.range (m + 1), sumFourSqCount i * sumFourSqCount (m - i) := by
  rw [← representationNumber_latticeEightSq m, latticeEightSq,
    isEven_latticeFourSq.representationNumber_orthSum m]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [representationNumber_latticeFourSq, representationNumber_latticeFourSq]

/-- **Jacobi's eight-square theorem**: for `n ≠ 0`,
`r₈(n) = 16 σ₃(n) - 32 [2 ∣ n] σ₃(n / 2) + 256 [4 ∣ n] σ₃(n / 4)`. -/
theorem sumEightSqCount_eq {n : ℕ} (hn : n ≠ 0) :
    (sumEightSqCount n : ℤ) =
      16 * (σ 3 n : ℤ) - 32 * (if 2 ∣ n then (σ 3 (n / 2) : ℤ) else 0) +
        256 * (if 4 ∣ n then (σ 3 (n / 4) : ℤ) else 0) := by
  have hL8 : ZLattice.IsEven latticeEightSq :=
    ZLattice.isEven_orthSum_iff.mpr ⟨isEven_latticeFourSq, isEven_latticeFourSq⟩
  have hdim8 : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) =
      2 * 4 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin]
  have hlev8 : ZLattice.level latticeEightSq = 4 := by
    rw [latticeEightSq, ZLattice.level_orthSum, level_latticeFourSq, Nat.lcm_self]
  have hsq8 : IsSquare (ZLattice.signedDiscr latticeEightSq) := by
    rw [latticeEightSq, ZLattice.signedDiscr_orthSum_of_even_left _ _
      (by rw [finrank_euclideanSpace_fin]; decide)]
    exact IsSquare.mul_self _
  let Θ₈ : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4 := thetaGamma0Form hL8 hdim8 hlev8 hsq8
  let G₈ : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4 :=
    (1 / 15 : ℂ) • raisedE4 4 1 (by norm_num) - (2 / 15 : ℂ) • raisedE4 4 2 (by norm_num) +
      (16 / 15 : ℂ) • raisedE4 4 4 (by norm_num)
  have hG8_zero : (qExpansion 1 G₈).coeff 0 = 1 := by
    rw [← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma0_map 4)]
    simp only [G₈, map_add, map_sub, map_smul, ModularForm.qExpansionLinearMap_apply,
      smul_eq_mul, qExpansion_coeff_raisedE4]
    norm_num
  have hG8_coeff (m : ℕ) (hm : m ≠ 0) :
      (qExpansion 1 G₈).coeff m =
        16 * (σ 3 m : ℂ) - 32 * (if 2 ∣ m then (σ 3 (m / 2) : ℂ) else 0) +
          256 * (if 4 ∣ m then (σ 3 (m / 4) : ℂ) else 0) := by
    rw [← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma0_map 4)]
    simp only [G₈, map_add, map_sub, map_smul, ModularForm.qExpansionLinearMap_apply,
      smul_eq_mul, qExpansion_coeff_raisedE4, hm, ↓reduceIte, one_dvd, Nat.div_one]
    split_ifs <;> ring
  have hθ : Θ₈ = G₈ := by
    refine eq_of_qExpansion_Gamma0_sturm fun i hi ↦ ?_
    have hidx : (Gamma0 4).index = 6 := by
      simpa using CongruenceSubgroup.Gamma0_prime_power_index 2 Nat.prime_two 2 (by norm_num)
    rw [hidx] at hi; have hi_le : i ≤ 2 := by omega
    rw [qExpansion_coeff_thetaGamma0Form, representationNumber_latticeEightSq]
    have hs4_2 : sumFourSqCount 2 = 24 := by
      have h2 := sumFourSqCount_eq (n := 2) (by norm_num)
      have hs2 : σ 1 2 = 3 := by decide +kernel
      rw [ite_eq_right (by norm_num), hs2] at h2; omega
    interval_cases i
    · rw [sumEightSqCount_zero, hG8_zero, Nat.cast_one]
    · rw [sumEightSqCount_eq_conv 1, Finset.sum_range_succ, Finset.sum_range_one,
        sumFourSqCount_zero, sumFourSqCount_one, hG8_coeff 1 (by norm_num)]
      norm_num [ArithmeticFunction.sigma_one]
    · rw [sumEightSqCount_eq_conv 2, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, sumFourSqCount_zero, sumFourSqCount_one, hs4_2,
        hG8_coeff 2 (by norm_num)]
      have hs3_2 : σ 3 2 = 9 := by decide +kernel
      have hs3_1 : σ 3 1 = 1 := by decide +kernel
      simp only [show ¬ 4 ∣ 2 by decide, ↓reduceIte, hs3_1, hs3_2]
      norm_num
  refine nat_cast_int_eq_of_thetaGamma0Form_eq _ _ _ _ hθ (representationNumber_latticeEightSq n) ?_
  rw [hG8_coeff n hn]
  split_ifs <;> push_cast <;> ring

private noncomputable abbrev spaceA2 :=
  (TauCeti.IntegralLattice.typeARootLattice 2).RealModelSpace
    (TauCeti.IntegralLattice.isPosDef_typeARootLattice 2)

private noncomputable def realModelA2 : Submodule ℤ spaceA2 :=
  (TauCeti.IntegralLattice.typeARootLattice 2).realModel
    (TauCeti.IntegralLattice.isPosDef_typeARootLattice 2)

private instance instDiscreteTopologyRealModelA2 : DiscreteTopology ↥realModelA2 := by
  unfold realModelA2; infer_instance

private instance instIsZLatticeRealModelA2 : IsZLattice ℝ realModelA2 := by
  unfold realModelA2; infer_instance

private noncomputable def realModelA2Equiv : realModelA2 ≃ ℤ × ℤ :=
  ((TauCeti.IntegralLattice.typeARootLattice 2).realModelCarrierEquiv
      (TauCeti.IntegralLattice.isPosDef_typeARootLattice 2)).symm.toEquiv.trans
    ((TauCeti.IntegralLattice.typeASimpleRootBasis 2).equivFun.toEquiv.trans
      { toFun := fun y ↦ (y 0, -y 1), invFun := fun p ↦ ![p.1, -p.2],
        left_inv := fun y ↦ by ext i; fin_cases i <;> simp,
        right_inv := fun p ↦ by ext <;> simp })

private lemma norm_sq_realModelA2 (v : realModelA2) :
    ‖(v : spaceA2)‖ ^ 2 =
      2 * (((realModelA2Equiv v).1 ^ 2 + (realModelA2Equiv v).1 * (realModelA2Equiv v).2 +
        (realModelA2Equiv v).2 ^ 2 : ℤ) : ℝ) := by
  let L := TauCeti.IntegralLattice.typeARootLattice 2
  let hL := TauCeti.IntegralLattice.isPosDef_typeARootLattice 2
  let w : L := (L.realModelCarrierEquiv hL).symm v
  have hv_eq : (v : spaceA2) = L.realModelMap hL w := by
    have h1 := congrArg Subtype.val ((L.realModelCarrierEquiv hL).apply_symm_apply v)
    rw [← L.coe_realModelCarrierEquiv hL w]
    exact h1.symm
  rw [hv_eq, L.norm_sq_realModelMap hL]
  let b := TauCeti.IntegralLattice.typeASimpleRootBasis 2
  let y : Fin 2 → ℤ := b.equivFun w
  have hw_eq : w = y 0 • b 0 + y 1 • b 1 := by
    conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_two]
    rfl
  have hnorm_w : (L.norm (w : Fin 2 → ℚ) : ℝ) = ((L.integralForm w w : ℤ) : ℝ) := by
    rw [← L.integralNorm_cast w, L.integralNorm_apply w]; rfl
  rw [hnorm_w]
  have hint : L.integralForm w w = 2 * y 0 ^ 2 - 2 * y 0 * y 1 + 2 * y 1 ^ 2 := by
    have hG (i j : Fin 2) : L.integralForm (b i) (b j) = CartanMatrix.A 2 i j := by
      rw [← L.gramMatrix_apply b i j]
      exact congrFun₂ (TauCeti.IntegralLattice.gramMatrix_typeASimpleRootBasis 2) i j
    have hA00 : CartanMatrix.A 2 0 0 = 2 := by decide
    have hA01 : CartanMatrix.A 2 0 1 = -1 := by decide
    have hA10 : CartanMatrix.A 2 1 0 = -1 := by decide
    have hA11 : CartanMatrix.A 2 1 1 = 2 := by decide
    conv_lhs => rw [hw_eq]
    simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      hG, hA00, hA01, hA10, hA11]; ring
  rw [hint]
  have hp : realModelA2Equiv v = (y 0, -y 1) := rfl
  rw [hp]; push_cast; ring

private noncomputable def latticeTwoA2 : Submodule ℤ (WithLp 2 (spaceA2 × spaceA2)) :=
  ZLattice.orthSum realModelA2 realModelA2

private instance instDiscreteTopologyLatticeTwoA2 : DiscreteTopology ↥latticeTwoA2 := by
  unfold latticeTwoA2; infer_instance

private instance instIsZLatticeLatticeTwoA2 : IsZLattice ℝ latticeTwoA2 := by
  unfold latticeTwoA2; infer_instance

private noncomputable def fin2ProdEquiv : (ℤ × ℤ) × (ℤ × ℤ) ≃ (Fin 2 → ℤ × ℤ) where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv p := by ext <;> simp
  right_inv x := by funext i; fin_cases i <;> rfl

private noncomputable def latticeTwoA2Equiv : latticeTwoA2 ≃ (Fin 2 → ℤ × ℤ) :=
  (ZLattice.orthSumEquivProd realModelA2 realModelA2).toEquiv.trans
    ((realModelA2Equiv.prodCongr realModelA2Equiv).trans fin2ProdEquiv)

private lemma norm_sq_latticeTwoA2 (v : latticeTwoA2) :
    ‖(v : WithLp 2 (spaceA2 × spaceA2))‖ ^ 2 =
      2 * ((∑ i : Fin 2, ((latticeTwoA2Equiv v i).1 ^ 2 +
        (latticeTwoA2Equiv v i).1 * (latticeTwoA2Equiv v i).2 +
        (latticeTwoA2Equiv v i).2 ^ 2) : ℤ) : ℝ) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hf := norm_sq_realModelA2 (ZLattice.orthSumEquivProd realModelA2 realModelA2 v).1
  have hs := norm_sq_realModelA2 (ZLattice.orthSumEquivProd realModelA2 realModelA2 v).2
  have hf_eq : ((ZLattice.orthSumEquivProd realModelA2 realModelA2 v).1 : spaceA2) =
      (v : WithLp 2 (spaceA2 × spaceA2)).fst :=
    ZLattice.coe_orthSumEquivProd_apply_fst (v : ZLattice.orthSum realModelA2 realModelA2)
  have hs_eq : ((ZLattice.orthSumEquivProd realModelA2 realModelA2 v).2 : spaceA2) =
      (v : WithLp 2 (spaceA2 × spaceA2)).snd :=
    ZLattice.coe_orthSumEquivProd_apply_snd (v : ZLattice.orthSum realModelA2 realModelA2)
  rw [hf_eq] at hf
  rw [hs_eq] at hs
  rw [hf, hs, Fin.sum_univ_two]
  have h0 : latticeTwoA2Equiv v 0 =
      realModelA2Equiv (ZLattice.orthSumEquivProd realModelA2 realModelA2 v).1 := rfl
  have h1 : latticeTwoA2Equiv v 1 =
      realModelA2Equiv (ZLattice.orthSumEquivProd realModelA2 realModelA2 v).2 := rfl
  rw [h0, h1]; push_cast; ring

private lemma isEven_realModelA2 : ZLattice.IsEven realModelA2 :=
  (TauCeti.IntegralLattice.isEven_realModel_iff _ _).mpr
    (TauCeti.IntegralLattice.isEven_typeARootLattice 2)

private lemma isEven_latticeTwoA2 : ZLattice.IsEven latticeTwoA2 :=
  ZLattice.isEven_orthSum_iff.mpr ⟨isEven_realModelA2, isEven_realModelA2⟩

private lemma level_latticeTwoA2 : ZLattice.level latticeTwoA2 = 3 := by
  rw [latticeTwoA2, ZLattice.level_orthSum, realModelA2,
    TauCeti.IntegralLattice.level_realModel_typeARootLattice_two, Nat.lcm_self]

private lemma signedDiscr_latticeTwoA2_isSquare :
    IsSquare (ZLattice.signedDiscr latticeTwoA2) := by
  rw [latticeTwoA2, ZLattice.signedDiscr_orthSum_of_even_left _ _
    (by simp [TauCeti.IntegralLattice.RealModelSpace.finrank_eq,
      TauCeti.IntegralLattice.finrank_carrier])]
  exact IsSquare.mul_self _

private lemma representationNumber_latticeTwoA2 (m : ℕ) :
    ZLattice.representationNumber latticeTwoA2 (2 * m) = sumTwoA2Count m :=
  representationNumber_eq_ncard_of_equiv latticeTwoA2 latticeTwoA2Equiv
    (fun x ↦ ∑ i, ((x i).1 ^ 2 + (x i).1 * (x i).2 + (x i).2 ^ 2)) norm_sq_latticeTwoA2 m

/-- **Lomadze's `s₄` formula**: for `n ≠ 0`, `s₄(n) = 12 σ₁(n) - 36 [3 ∣ n] σ₁(n / 3)`. -/
theorem sumTwoA2Count_eq {n : ℕ} (hn : n ≠ 0) :
    (sumTwoA2Count n : ℤ) =
      12 * (σ 1 n : ℤ) - 36 * if 3 ∣ n then (σ 1 (n / 3) : ℤ) else 0 := by
  have hdim : Module.finrank ℝ (WithLp 2 (spaceA2 × spaceA2)) = 2 * 2 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
      TauCeti.IntegralLattice.RealModelSpace.finrank_eq, TauCeti.IntegralLattice.finrank_carrier,
      Module.finrank_fin_fun]
  let Θ_s4 : ModularForm ((Gamma0 3).map (mapGL ℝ)) 2 :=
    thetaGamma0Form isEven_latticeTwoA2 hdim level_latticeTwoA2 signedDiscr_latticeTwoA2_isSquare
  let G_s4 : ModularForm ((Gamma0 3).map (mapGL ℝ)) 2 := (-1 / 2 : ℂ) • correctedE2 3
  have hG4 (m : ℕ) : (qExpansion 1 G_s4).coeff m =
      (-1 / 2 : ℂ) * (qExpansion 1 (correctedE2 3)).coeff m := by
    rw [← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma0_map 3)]
    simp [G_s4]
  have hθ : Θ_s4 = G_s4 := by
    refine eq_of_qExpansion_Gamma0_sturm fun i hi ↦ ?_
    have hidx : (Gamma0 3).index = 4 := CongruenceSubgroup.Gamma0_prime_index 3 Nat.prime_three
    rw [hidx] at hi; norm_num at hi; subst hi
    rw [qExpansion_coeff_thetaGamma0Form, representationNumber_latticeTwoA2, sumTwoA2Count_zero,
      hG4, qExpansion_coeff_correctedE2]; norm_num
  refine nat_cast_int_eq_of_thetaGamma0Form_eq _ _ _ _ hθ (representationNumber_latticeTwoA2 n) ?_
  rw [hG4, qExpansion_coeff_correctedE2, ite_eq_right hn]
  split_ifs <;> push_cast <;> ring

private noncomputable def latticeFourA2 :
    Submodule ℤ (WithLp 2 (WithLp 2 (spaceA2 × spaceA2) × WithLp 2 (spaceA2 × spaceA2))) :=
  ZLattice.orthSum latticeTwoA2 latticeTwoA2

private instance instDiscreteTopologyLatticeFourA2 : DiscreteTopology ↥latticeFourA2 := by
  unfold latticeFourA2; infer_instance

private instance instIsZLatticeLatticeFourA2 : IsZLattice ℝ latticeFourA2 := by
  unfold latticeFourA2; infer_instance

private noncomputable def latticeFourA2Equiv : latticeFourA2 ≃ (Fin 4 → ℤ × ℤ) :=
  orthSumDoubleEquiv latticeTwoA2 latticeTwoA2Equiv

private lemma norm_sq_latticeFourA2 (v : latticeFourA2) :
    ‖(v : WithLp 2 (WithLp 2 (spaceA2 × spaceA2) × WithLp 2 (spaceA2 × spaceA2)))‖ ^ 2 =
      2 * ((∑ i : Fin 4, ((latticeFourA2Equiv v i).1 ^ 2 +
        (latticeFourA2Equiv v i).1 * (latticeFourA2Equiv v i).2 +
        (latticeFourA2Equiv v i).2 ^ 2) : ℤ) : ℝ) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hf := norm_sq_latticeTwoA2 (ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).1
  have hs := norm_sq_latticeTwoA2 (ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).2
  have hf_eq : ((ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).1 :
      WithLp 2 (spaceA2 × spaceA2)) =
      (v : WithLp 2 (WithLp 2 (spaceA2 × spaceA2) × WithLp 2 (spaceA2 × spaceA2))).fst :=
    ZLattice.coe_orthSumEquivProd_apply_fst (v : ZLattice.orthSum latticeTwoA2 latticeTwoA2)
  have hs_eq : ((ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).2 :
      WithLp 2 (spaceA2 × spaceA2)) =
      (v : WithLp 2 (WithLp 2 (spaceA2 × spaceA2) × WithLp 2 (spaceA2 × spaceA2))).snd :=
    ZLattice.coe_orthSumEquivProd_apply_snd (v : ZLattice.orthSum latticeTwoA2 latticeTwoA2)
  rw [hf_eq] at hf
  rw [hs_eq] at hs
  rw [hf, hs, Fin.sum_univ_four]
  have h0 : latticeFourA2Equiv v 0 =
      latticeTwoA2Equiv (ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).1 0 := rfl
  have h1 : latticeFourA2Equiv v 1 =
      latticeTwoA2Equiv (ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).1 1 := rfl
  have h2 : latticeFourA2Equiv v 2 =
      latticeTwoA2Equiv (ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).2 0 := rfl
  have h3 : latticeFourA2Equiv v 3 =
      latticeTwoA2Equiv (ZLattice.orthSumEquivProd latticeTwoA2 latticeTwoA2 v).2 1 := rfl
  rw [h0, h1, h2, h3, Fin.sum_univ_two, Fin.sum_univ_two]; push_cast; ring

private lemma representationNumber_latticeFourA2 (m : ℕ) :
    ZLattice.representationNumber latticeFourA2 (2 * m) = sumFourA2Count m :=
  representationNumber_eq_ncard_of_equiv latticeFourA2 latticeFourA2Equiv
    (fun x ↦ ∑ i, ((x i).1 ^ 2 + (x i).1 * (x i).2 + (x i).2 ^ 2)) norm_sq_latticeFourA2 m

/-- **Lomadze's `s₈` formula**: for `n ≠ 0`, `s₈(n) = 24 σ₃(n) + 216 [3 ∣ n] σ₃(n / 3)`. -/
theorem sumFourA2Count_eq {n : ℕ} (hn : n ≠ 0) :
    (sumFourA2Count n : ℤ) = 24 * (σ 3 n : ℤ) + 216 * if 3 ∣ n then (σ 3 (n / 3) : ℤ) else 0 := by
  have hL4A2 : ZLattice.IsEven latticeFourA2 :=
    ZLattice.isEven_orthSum_iff.mpr ⟨isEven_latticeTwoA2, isEven_latticeTwoA2⟩
  have hdim_two : Module.finrank ℝ (WithLp 2 (spaceA2 × spaceA2)) = 4 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
      TauCeti.IntegralLattice.RealModelSpace.finrank_eq, TauCeti.IntegralLattice.finrank_carrier,
      Module.finrank_fin_fun]
  have hdim : Module.finrank ℝ (WithLp 2
      (WithLp 2 (spaceA2 × spaceA2) × WithLp 2 (spaceA2 × spaceA2))) = 2 * 4 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, hdim_two]
  have hlev : ZLattice.level latticeFourA2 = 3 := by
    rw [latticeFourA2, ZLattice.level_orthSum, level_latticeTwoA2, Nat.lcm_self]
  have hsq : IsSquare (ZLattice.signedDiscr latticeFourA2) := by
    rw [latticeFourA2, ZLattice.signedDiscr_orthSum_of_even_left _ _ ⟨2, by rw [hdim_two]⟩]
    exact IsSquare.mul_self _
  let Θ_s8 : ModularForm ((Gamma0 3).map (mapGL ℝ)) 4 := thetaGamma0Form hL4A2 hdim hlev hsq
  let G_s8 : ModularForm ((Gamma0 3).map (mapGL ℝ)) 4 :=
    (1 / 10 : ℂ) • raisedE4 3 1 (by norm_num) + (9 / 10 : ℂ) • raisedE4 3 3 (by norm_num)
  have hG_zero : (qExpansion 1 G_s8).coeff 0 = 1 := by
    rw [← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma0_map 3)]
    simp only [G_s8, map_add, map_smul, ModularForm.qExpansionLinearMap_apply,
      smul_eq_mul, qExpansion_coeff_raisedE4]
    norm_num
  have hG_coeff (m : ℕ) (hm : m ≠ 0) :
      (qExpansion 1 G_s8).coeff m =
        24 * (σ 3 m : ℂ) + 216 * (if 3 ∣ m then (σ 3 (m / 3) : ℂ) else 0) := by
    rw [← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma0_map 3)]
    simp only [G_s8, map_add, map_smul, ModularForm.qExpansionLinearMap_apply,
      smul_eq_mul, qExpansion_coeff_raisedE4, hm, ↓reduceIte, one_dvd, Nat.div_one]
    split_ifs <;> ring
  have hθ : Θ_s8 = G_s8 := by
    refine eq_of_qExpansion_Gamma0_sturm fun i hi ↦ ?_
    have hidx : (Gamma0 3).index = 4 := CongruenceSubgroup.Gamma0_prime_index 3 Nat.prime_three
    rw [hidx] at hi; have hi_le : i ≤ 1 := by omega
    rw [qExpansion_coeff_thetaGamma0Form, representationNumber_latticeFourA2]
    interval_cases i
    · rw [sumFourA2Count_zero, hG_zero, Nat.cast_one]
    · have hs2_1 : sumTwoA2Count 1 = 12 := by
        have h1 := sumTwoA2Count_eq (n := 1) (by norm_num)
        rw [ite_eq_right (by norm_num), ArithmeticFunction.sigma_one] at h1; omega
      have hconv : sumFourA2Count 1 =
          ∑ j ∈ Finset.range 2, sumTwoA2Count j * sumTwoA2Count (1 - j) := by
        rw [← representationNumber_latticeFourA2, latticeFourA2,
          isEven_latticeTwoA2.representationNumber_orthSum 1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [representationNumber_latticeTwoA2, representationNumber_latticeTwoA2]
      rw [hconv, Finset.sum_range_succ, Finset.sum_range_one, sumTwoA2Count_zero, hs2_1,
        hG_coeff 1 (by norm_num)]
      norm_num [ArithmeticFunction.sigma_one]
  refine nat_cast_int_eq_of_thetaGamma0Form_eq _ _ _ _ hθ (representationNumber_latticeFourA2 n) ?_
  rw [hG_coeff n hn]
  split_ifs <;> push_cast <;> ring

end ModularForm

end
