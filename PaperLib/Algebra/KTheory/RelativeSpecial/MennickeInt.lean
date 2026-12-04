module

public import PaperLib.Algebra.KTheory.RelativeSpecial.ExactSequence
public import PaperLib.RingTheory.UnimodularRow.BassStableRange

import PaperLib.Algebra.KTheory.Determinant.Splitting
import PaperLib.RingTheory.UnimodularRow.KrullStableRank
import PaperLib.RingTheory.UnimodularRow.SemisimpleStableRange
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Relative Bass Surjective Stability, Mennicke Symbols, and Mennicke's Theorem over `ℤ`

For a commutative ring `R` and an ideal `I : Ideal R`, this module establishes Bass's relative
surjective stability theorem for `SK₁(R, I)`, constructs relative Mennicke symbols with full
bimultiplicativity over arbitrary commutative rings, proves Mennicke's theorem `SK₁(ℤ, I) = 1` for
every ideal `I` of `ℤ`, and deduces that `SK₁(R, I) →* SK₁(R)` is an isomorphism whenever
`R ⧸ I ≃+* ZMod n` (`n ≥ 0`):

1. **Relative Bass surjective stability and stable-range-one vanishing**:
   * Whenever `1 ≤ d`, `Ring.HasStableRange d R`, and `d ≤ n`,
     `PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n` and
     `PaperLib.Algebra.KTheory.SpecialK1.mkSL n` are surjective
     (`TauCeti.RelativeSpecialK1.mkSL_surjective_of_hasStableRange`,
     `TauCeti.SpecialK1.mkSL_surjective_of_hasStableRange`).
   * When `Ring.HasStableRange 1 S`, both `SK₁(S, I)` and `SK₁(S)` are trivial
     (`TauCeti.RelativeSpecialK1.instSubsingletonOfHasStableRangeOne`,
     `TauCeti.SpecialK1.instSubsingletonOfHasStableRangeOne`), yielding `SK₁(S) = 1` for Artinian
     and finite commutative rings and `SK₁(ZMod n) = 1` for all `n : ℕ`
     (`TauCeti.instSubsingletonSpecialK1ZMod`, `TauCeti.SpecialK1.subsingleton_zmod`).
2. **Relative Mennicke symbols and bimultiplicativity**:
   * Every unimodular pair `(a, b)` with `a - 1 ∈ I`, `b ∈ I`, and `IsCoprime a b` completes to
     `TauCeti.RelativeSpecialK1.mennickeMatrix R I ha hb hcop : relativeSL 2 R I`, whose class
     `TauCeti.RelativeSpecialK1.mennickeSymbol R I ha hb hcop : RelativeSpecialK1 R I` depends only
     on `(a, b)` (`TauCeti.RelativeSpecialK1.mennickeSymbol_eq_mkSL_two`), vanishes at `a = 1` or
     `b = 0`, is invariant under `a ↦ a + t * b` (`∀ t : R`) and `b ↦ b + s * a` (`∀ s ∈ I`), and
     is bimultiplicative (`TauCeti.RelativeSpecialK1.mennickeSymbol_mul_left`,
     `TauCeti.RelativeSpecialK1.mennickeSymbol_mul_right`).
3. **Mennicke's theorem (`SK₁(ℤ, I) = 1`), `K₂(ℤ) ↠ K₂(ℤ/nℤ)`, and relative `ℤ/nℤ`-isomorphism**:
   * Combining `Ring.hasStableRange_two_int`, bimultiplicativity, Fermat's Little Theorem, and
     Dirichlet's theorem proves `SK₁(ℤ, I) = 1` for all ideals `I : Ideal ℤ`
     (`TauCeti.instSubsingletonRelativeSpecialK1Int`), surjectivity of `K₂(ℤ) → K₂(ZMod n)` for
     every `n : ℕ` (`PaperLib.Algebra.KTheory.AlgebraicK2.map_intCast_zmod_surjective`), and the
     canonical
     isomorphism `TauCeti.RelativeSpecialK1.equivSpecialK1OfQuotientZMod : SK₁(R, I) ≃* SK₁(R)`
     whenever `(R ⧸ I) ≃+* ZMod n`.

## Main declarations

* `TauCeti.RelativeSpecialK1.mkSL_surjective_of_hasStableRange`,
  `TauCeti.RelativeSpecialK1.mkSL_two_surjective_of_hasStableRange_two`,
  `TauCeti.SpecialK1.mkSL_surjective_of_hasStableRange`,
  `TauCeti.SpecialK1.mkSL_two_surjective_of_hasStableRange_two`,
  `TauCeti.SpecialK1.map_surjective_of_hasStableRange_two`,
  `TauCeti.RelativeSpecialK1.instSubsingletonOfHasStableRangeOne`,
  `TauCeti.SpecialK1.instSubsingletonOfHasStableRangeOne`,
  `TauCeti.SpecialK1.subsingleton_of_isArtinianRing`, `TauCeti.SpecialK1.subsingleton_of_finite`,
  `TauCeti.instSubsingletonSpecialK1ZMod`, `TauCeti.SpecialK1.subsingleton_zmod`.
* `TauCeti.RelativeSpecialK1.mennickeMatrix`, `TauCeti.RelativeSpecialK1.mennickeSymbol`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_eq_mkSL_two`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_surjective_of_hasStableRange_two`,
  `TauCeti.RelativeSpecialK1.map_mennickeSymbol`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_one_right`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_zero_left`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_add_mul_right`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_add_mul_left`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_mul_left`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_mul_right`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_pow_left`,
  `TauCeti.RelativeSpecialK1.mennickeSymbol_pow_right`.
* `TauCeti.RelativeSpecialK1.mennickeSymbol_int_eq_one`,
  `TauCeti.instSubsingletonRelativeSpecialK1Int`, `TauCeti.RelativeSpecialK1.subsingleton_int`,
  `PaperLib.Algebra.KTheory.AlgebraicK2.map_intCast_zmod_surjective`,
  `PaperLib.Algebra.KTheory.AlgebraicK2.map_quotientMk_surjective_of_quotientEquivZMod`,
  `TauCeti.RelativeSpecialK1.connectingHom_eq_one_of_quotientEquivZMod`,
  `TauCeti.RelativeSpecialK1.toSpecialK1_bijective_of_quotientEquivZMod`,
  `TauCeti.RelativeSpecialK1.equivSpecialK1OfQuotientZMod`,
  `TauCeti.RelativeSpecialK1.toSpecialK1_bijective_of_quotientEquivIntQuotientSpan`,
  `TauCeti.RelativeSpecialK1.equivSpecialK1OfQuotientIntQuotientSpan`.
-/

public section

open PaperLib.Algebra.KTheory
noncomputable section
open Matrix
open PaperLib.Algebra.KTheory (RelativeSpecialK1 SpecialK1 coe_mapRelativeSL coe_stabilizeRelativeSL
  coe_stabilizeSL_apply conjRelativeSL conj_mem_relativeElementarySubgroup
  det_eq_one_of_mem_relativeElementarySubgroup glOfUnits lowerBlockGL_mem_relativeElementarySubgroup
  mapRelativeSL map_mk_eq_one_of_mem_relativeElementarySubgroup mem_relativeSL_iff
  reindexGL_fromBlocksGL_inv_mem_relativeElementarySubgroup relativeElementarySubgroup
  relativeElementarySubgroup_le_iff relativeSL stabilizeRelativeSL stabilizeSL
  toGL_coe_conjRelativeSL toGL_stabilizeSL transvectionUnit_mem_relativeElementarySubgroup
  upperBlockGL_mem_relativeElementarySubgroup)
namespace TauCeti

/-! ## 1. Relative Bass surjective stability and stable-range-one vanishing -/

section SurjectiveStability
variable {R S : Type*} [CommRing R] [CommRing S]
private def slOfGLDetEqOne {n : ℕ} (u : GL (Fin n) R)
    (hdet : Matrix.GeneralLinearGroup.det u = 1) : Matrix.SpecialLinearGroup (Fin n) R :=
  ⟨(u : Matrix (Fin n) (Fin n) R),
    by rw [← Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]⟩
private def relativeSLOfGL {n : ℕ} {I : Ideal R} (u : GL (Fin n) R)
    (hdet : Matrix.GeneralLinearGroup.det u = 1)
    (hmap : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u = 1) : relativeSL n R I :=
  ⟨slOfGLDetEqOne u hdet, by
    rw [mem_relativeSL_iff]; intro i j
    have hij : ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u : GL (Fin n) (R ⧸ I)) :
        Matrix (Fin n) (Fin n) (R ⧸ I)) i j = (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j := by
      rw [hmap, Units.val_one]
    change Ideal.Quotient.mk I ((u : Matrix (Fin n) (Fin n) R) i j) =
      (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j at hij
    have hone : (1 : Matrix (Fin n) (Fin n) (R ⧸ I)) i j =
        Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) R) i j) := by
      simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk I)]
    rwa [hone, Ideal.Quotient.eq] at hij⟩
private def relativeSLOfMemRelativeElementary {n : ℕ} {I : Ideal R} {g : GL (Fin n) R}
    (hg : g ∈ relativeElementarySubgroup n R I) : relativeSL n R I :=
  relativeSLOfGL g (det_eq_one_of_mem_relativeElementarySubgroup hg)
    (map_mk_eq_one_of_mem_relativeElementarySubgroup hg)
@[simp] private lemma toGL_relativeSLOfMemRelativeElementary {n : ℕ} {I : Ideal R}
    {g : GL (Fin n) R} (hg : g ∈ relativeElementarySubgroup n R I) :
    (relativeSLOfMemRelativeElementary hg).1.toGL = g := Units.ext rfl
private lemma mkSL_relativeSLOfMemRelativeElementary {n : ℕ} {I : Ideal R} {g : GL (Fin n) R}
    (hg : g ∈ relativeElementarySubgroup n R I) :
    PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n
      (relativeSLOfMemRelativeElementary hg) = 1 :=
  PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_eq_one_iff.mpr ⟨n, le_rfl, by simpa using hg⟩
private lemma mkSL_eq_of_toGL_mul_right_mem_relativeElementary {n : ℕ} {I : Ideal R}
    {A B : relativeSL n R I} {g : GL (Fin n) R} (hg : g ∈ relativeElementarySubgroup n R I)
    (hB : B.1.toGL = A.1.toGL * g) :
    PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n B =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n A := by
  have hBeq : B = A * relativeSLOfMemRelativeElementary hg :=
    Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective
      (by rw [hB, Subgroup.coe_mul, map_mul, toGL_relativeSLOfMemRelativeElementary]))
  rw [hBeq, map_mul, mkSL_relativeSLOfMemRelativeElementary hg, mul_one]
private lemma mkSL_eq_of_toGL_mul_left_mem_relativeElementary {n : ℕ} {I : Ideal R}
    {A B : relativeSL n R I} {g : GL (Fin n) R} (hg : g ∈ relativeElementarySubgroup n R I)
    (hB : B.1.toGL = g * A.1.toGL) :
    PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n B =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n A := by
  have hBeq : B = relativeSLOfMemRelativeElementary hg * A :=
    Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective
      (by rw [hB, Subgroup.coe_mul, map_mul, toGL_relativeSLOfMemRelativeElementary]))
  rw [hBeq, map_mul, mkSL_relativeSLOfMemRelativeElementary hg, one_mul]
private lemma reindexGL_mem_relativeElementarySubgroup {m n : ℕ} (σ : Fin m ≃ Fin n)
    {I : Ideal R} {g : GL (Fin m) R} (hg : g ∈ relativeElementarySubgroup m R I) :
    σ.reindexGL R g ∈ relativeElementarySubgroup n R I :=
  (show (relativeElementarySubgroup m R I).map (σ.reindexGL R) ≤
      relativeElementarySubgroup n R I from
    Subgroup.map_le_iff_le_comap.mpr
      (relativeElementarySubgroup_le_iff.mpr fun e he i j hij {a} ha ↦ by
        rw [Subgroup.mem_comap]
        change (σ.reindexGL R) (e * transvectionUnit hij a * e⁻¹) ∈ relativeElementarySubgroup n R I
        rw [map_mul, map_mul, map_inv, σ.reindexGL_transvectionUnit]
        have he' : σ.reindexGL R e ∈ elementarySubgroup (Fin n) R := by
          rw [← σ.map_reindexGL_elementarySubgroup (A := R)]; exact ⟨e, he, rfl⟩
        exact conj_mem_relativeElementarySubgroup he'
          (transvectionUnit_mem_relativeElementarySubgroup (σ.injective.ne hij) ha))) ⟨g, hg, rfl⟩
private def finOneSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
private lemma finOneSumEquiv_inl_zero (k : ℕ) :
    finOneSumEquiv k (Sum.inl 0) = 0 := by ext; simp [finOneSumEquiv]
private lemma finOneSumEquiv_inr (k : ℕ) (i : Fin k) :
    finOneSumEquiv k (Sum.inr i) = i.succ := by ext; simp [finOneSumEquiv]
private lemma finOneSumEquiv_reindexGL_eq {k : ℕ} (G : GL (Fin 1 ⊕ Fin k) R) :
    (finOneSumEquiv k).reindexGL R G =
      (finCongr (Nat.add_comm 1 k)).reindexGL R (finSumFinEquiv.reindexGL R G) := by
  ext i j; simp [finOneSumEquiv, Equiv.coe_reindexGL]
private lemma finOneSumEquiv_upperBlockGL_mem_relativeElementary {k : ℕ} {I : Ideal R}
    {X : Matrix (Fin 1) (Fin k) R} (hX : ∀ i j, X i j ∈ I) :
    (finOneSumEquiv k).reindexGL R (upperBlockGL X) ∈ relativeElementarySubgroup (k + 1) R I := by
  rw [finOneSumEquiv_reindexGL_eq]
  exact reindexGL_mem_relativeElementarySubgroup _ (upperBlockGL_mem_relativeElementarySubgroup hX)
private lemma finOneSumEquiv_lowerBlockGL_mem_relativeElementary {k : ℕ} {I : Ideal R}
    {Y : Matrix (Fin k) (Fin 1) R} (hY : ∀ i j, Y i j ∈ I) :
    (finOneSumEquiv k).reindexGL R (lowerBlockGL Y) ∈ relativeElementarySubgroup (k + 1) R I := by
  rw [finOneSumEquiv_reindexGL_eq]
  exact reindexGL_mem_relativeElementarySubgroup _ (lowerBlockGL_mem_relativeElementarySubgroup hY)
private lemma finOneSumEquiv_upperBlockGL_mem_elementary {k : ℕ} (X : Matrix (Fin 1) (Fin k) R) :
    (finOneSumEquiv k).reindexGL R (upperBlockGL X) ∈ elementarySubgroup (Fin (k + 1)) R := by
  rw [← (finOneSumEquiv k).map_reindexGL_elementarySubgroup (A := R)]
  exact ⟨upperBlockGL X, upperBlockGL_mem_elementarySubgroup X, rfl⟩
private lemma finOneSumEquiv_lowerBlockGL_mem_elementary {k : ℕ} (Y : Matrix (Fin k) (Fin 1) R) :
    (finOneSumEquiv k).reindexGL R (lowerBlockGL Y) ∈ elementarySubgroup (Fin (k + 1)) R := by
  rw [← (finOneSumEquiv k).map_reindexGL_elementarySubgroup (A := R)]
  exact ⟨lowerBlockGL Y, lowerBlockGL_mem_elementarySubgroup Y, rfl⟩
private lemma vecMul_reindexGL_finOneSumEquiv {k : ℕ} (v : Fin (k + 1) → R)
    (G : GL (Fin 1 ⊕ Fin k) R) (p : Fin 1 ⊕ Fin k) :
    vecMul v (((finOneSumEquiv k).reindexGL R G : GL (Fin (k + 1)) R) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) R) (finOneSumEquiv k p) =
      vecMul (v ∘ finOneSumEquiv k) (G : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) R) p := by
  rw [Equiv.coe_reindexGL, vecMul, vecMul, dotProduct, dotProduct,
    ← (finOneSumEquiv k).sum_comp]; simp
private lemma vecMul_sumElim_upperBlockGL {k : ℕ} (c : R) (w : Fin k → R)
    (X : Matrix (Fin 1) (Fin k) R) :
    vecMul (Sum.elim (fun _ : Fin 1 ↦ c) w) (upperBlockGL X).val =
      Sum.elim (fun _ ↦ c) (fun i ↦ w i + c * X 0 i) := by
  ext (p | i)
  · fin_cases p; simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, add_comm]
private lemma vecMul_sumElim_lowerBlockGL {k : ℕ} (c : R) (w : Fin k → R)
    (Y : Matrix (Fin k) (Fin 1) R) :
    vecMul (Sum.elim (fun _ : Fin 1 ↦ c) w) (lowerBlockGL Y).val =
      Sum.elim (fun _ ↦ c + ∑ i : Fin k, w i * Y i 0) w := by
  ext (p | i)
  · fin_cases p
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl,
      Sum.elim_inr, coe_lowerBlockGL, fromBlocks_apply₁₁, fromBlocks_apply₂₁]
    have h10 : (1 : Matrix (Fin 1) (Fin 1) R) 0 ⟨0, zero_lt_one⟩ = 1 := rfl
    rw [h10, mul_one]; rfl
  · simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
private lemma step1_clear_zero_entry {d k : ℕ} (hd : 1 ≤ d) [Ring.HasStableRange d R]
    (hdk : d ≤ k) {I : Ideal R} (A : relativeSL (k + 1) R I) :
    ∃ (A₁ : relativeSL (k + 1) R I) (u : Fin k → R),
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₁ =
        PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A ∧
      (A₁.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) 0 = 0 ∧
      ∑ i : Fin k, u i * (A₁.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) i.succ = 1 := by
  have hk : 1 ≤ k := hd.trans hdk
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R := A.1.1
  let W : Matrix (Fin (k + 1)) (Fin (k + 1)) R := (A.1⁻¹).1
  have hMW : M * W = 1 := by change (A.1 * A.1⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
  let a : Fin k → R := fun i ↦ M (Fin.last k) i.succ
  let x : Fin k → R := fun i ↦ W i.succ (Fin.last k); let b : R := M (Fin.last k) 0
  have hbI : b ∈ I := by
    have h0last : (Fin.last k : Fin (k + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
    simpa [b, M, Matrix.one_apply, h0last] using (mem_relativeSL_iff.mp A.2) (Fin.last k) 0
  have hab : x ⬝ᵥ a + W 0 (Fin.last k) * b = 1 := by
    have hlast := congrFun (congrFun hMW (Fin.last k)) (Fin.last k)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_succ] at hlast
    calc x ⬝ᵥ a + W 0 (Fin.last k) * b = b * W 0 (Fin.last k) + ∑ i : Fin k, a i * x i := by
          rw [dotProduct, add_comm, mul_comm (W 0 (Fin.last k)) b]
          exact congrArg (b * _ + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (a i))
      _ = 1 := hlast
  obtain ⟨s, u, _, hu⟩ := Ring.HasStableRange.exists_unimodular_add_mul_of_le hdk hab
  let a' : Fin k → R := fun i ↦ a i + s i * b
  let Smat : Matrix (Fin 1) (Fin k) R := Matrix.of fun _ j ↦ s j
  let Umat : Matrix (Fin k) (Fin 1) R := Matrix.of fun i _ ↦ -(b * u i)
  let σ := finOneSumEquiv k
  let G : GL (Fin (k + 1)) R :=
    σ.reindexGL R (upperBlockGL Smat) * σ.reindexGL R (lowerBlockGL Umat) *
      (σ.reindexGL R (upperBlockGL Smat))⁻¹
  have hG_mem : G ∈ relativeElementarySubgroup (k + 1) R I :=
    conj_mem_relativeElementarySubgroup (finOneSumEquiv_upperBlockGL_mem_elementary Smat)
      (finOneSumEquiv_lowerBlockGL_mem_relativeElementary fun i _ ↦
        I.neg_mem (I.mul_mem_right (u i) hbI))
  let A₁ : relativeSL (k + 1) R I := A * relativeSLOfMemRelativeElementary hG_mem
  have hmk : PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₁ =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A :=
    mkSL_eq_of_toGL_mul_right_mem_relativeElementary hG_mem (by simp [A₁, Subgroup.coe_mul])
  have hr₀ : M (Fin.last k) ∘ σ = Sum.elim (fun _ ↦ b) a := by
    ext (p | i) <;> [fin_cases p; skip] <;>
      simp [σ, finOneSumEquiv_inl_zero, finOneSumEquiv_inr, a, b]
  have ha'_eq : (fun i : Fin k ↦ a i + b * Smat 0 i) = a' := by ext i; simp [Smat, a', mul_comm]
  have hsum0 : b + ∑ i : Fin k, a' i * Umat i 0 = 0 := by
    have hsum : (∑ i : Fin k, a' i * Umat i 0) = -(b * (u ⬝ᵥ a')) := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Umat]; ring
    rw [hsum, hu, mul_one, add_neg_cancel]
  have hA₁_row : ∀ p : Fin 1 ⊕ Fin k,
      (A₁.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) (σ p) =
        Sum.elim (fun _ ↦ 0) a' p := fun p ↦ by
    have hmul : (A₁.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) (σ p) =
        vecMul (M (Fin.last k)) G.val (σ p) := by change (M * G.val) (Fin.last k) (σ p) = _; rfl
    have hG_re : G = σ.reindexGL R
        (upperBlockGL Smat * lowerBlockGL Umat * (upperBlockGL Smat)⁻¹) := by
      dsimp only [G]; rw [← map_inv, ← map_mul, ← map_mul]
    rw [hmul, hG_re, vecMul_reindexGL_finOneSumEquiv, hr₀]
    change vecMul (Sum.elim (fun _ ↦ b) a)
      ((upperBlockGL Smat).val * (lowerBlockGL Umat).val * ((upperBlockGL Smat)⁻¹).val) p = _
    rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_sumElim_upperBlockGL, ha'_eq,
      vecMul_sumElim_lowerBlockGL, hsum0, congrArg Units.val (upperBlockGL_inv Smat),
      vecMul_sumElim_upperBlockGL]; simp
  refine ⟨A₁, u, hmk, by simpa [σ, finOneSumEquiv_inl_zero] using hA₁_row (Sum.inl 0), ?_⟩
  have hsucc : ∀ i : Fin k,
      (A₁.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) i.succ = a' i := fun i ↦ by
    simpa [σ, finOneSumEquiv_inr] using hA₁_row (Sum.inr i)
  simpa only [hsucc, dotProduct, a'] using hu
private lemma step2_make_last_one {k : ℕ} (hk : 1 ≤ k) {I : Ideal R}
    (A₁ : relativeSL (k + 1) R I) (u : Fin k → R)
    (h0 : (A₁.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) 0 = 0)
    (hu : ∑ i : Fin k,
      u i * (A₁.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) i.succ = 1) :
    ∃ A₂ : relativeSL (k + 1) R I,
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₂ =
        PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₁ ∧
      (A₂.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) (Fin.last k) = 1 := by
  let M₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) R := A₁.1.1
  let a' : Fin k → R := fun i ↦ M₁ (Fin.last k) i.succ
  let lastK : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hlast_succ : lastK.succ = Fin.last k := by ext; simp [lastK]; omega
  have ha'_last_mem : 1 - a' lastK ∈ I := by
    have hsub : a' lastK - 1 ∈ I := by
      simpa [a', M₁, hlast_succ] using (mem_relativeSL_iff.mp A₁.2) (Fin.last k) (Fin.last k)
    simpa using I.neg_mem hsub
  let Kmat : Matrix (Fin k) (Fin 1) R := Matrix.of fun i _ ↦ u i
  let Lmat : Matrix (Fin 1) (Fin k) R := Matrix.single 0 lastK (1 - a' lastK)
  let σ := finOneSumEquiv k
  let H : GL (Fin (k + 1)) R :=
    σ.reindexGL R (lowerBlockGL Kmat) * σ.reindexGL R (upperBlockGL Lmat) *
      (σ.reindexGL R (lowerBlockGL Kmat))⁻¹
  have hH_mem : H ∈ relativeElementarySubgroup (k + 1) R I :=
    conj_mem_relativeElementarySubgroup (finOneSumEquiv_lowerBlockGL_mem_elementary Kmat)
      (finOneSumEquiv_upperBlockGL_mem_relativeElementary fun i j ↦ by
        simp only [Lmat, Matrix.single_apply]; split_ifs <;> [exact ha'_last_mem; exact I.zero_mem])
  let A₂ : relativeSL (k + 1) R I := A₁ * relativeSLOfMemRelativeElementary hH_mem
  have hmk : PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₂ =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₁ :=
    mkSL_eq_of_toGL_mul_right_mem_relativeElementary hH_mem (by simp [A₂, Subgroup.coe_mul])
  have hr₁ : M₁ (Fin.last k) ∘ σ = Sum.elim (fun _ ↦ 0) a' := by
    ext (p | i)
    · fin_cases p; simpa [M₁, σ, finOneSumEquiv_inl_zero] using h0
    · simp [σ, finOneSumEquiv_inr, a']
  have hsum1 : (0 : R) + ∑ i : Fin k, a' i * Kmat i 0 = 1 := by
    rw [zero_add]; simpa [Kmat, mul_comm] using hu
  refine ⟨A₂, hmk, ?_⟩
  have hH_re : H = σ.reindexGL R
      (lowerBlockGL Kmat * upperBlockGL Lmat * (lowerBlockGL Kmat)⁻¹) := by
    dsimp only [H]; rw [← map_inv, ← map_mul, ← map_mul]
  have hlast_eq : σ (Sum.inr lastK) = Fin.last k := by rw [finOneSumEquiv_inr, hlast_succ]
  have hA₂_entry : (A₂.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k)
      (σ (Sum.inr lastK)) = 1 := by
    change vecMul (M₁ (Fin.last k)) H.val (σ (Sum.inr lastK)) = 1
    rw [hH_re, vecMul_reindexGL_finOneSumEquiv, hr₁]
    change vecMul (Sum.elim (fun _ ↦ 0) a')
      ((lowerBlockGL Kmat).val * (upperBlockGL Lmat).val * ((lowerBlockGL Kmat)⁻¹).val)
        (Sum.inr lastK) = 1
    rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_sumElim_lowerBlockGL, hsum1,
      vecMul_sumElim_upperBlockGL, congrArg Units.val (lowerBlockGL_inv Kmat),
      vecMul_sumElim_lowerBlockGL]; simp [Lmat]
  rwa [hlast_eq] at hA₂_entry
private lemma step3_stabilize_of_last_one {k : ℕ} {I : Ideal R} (A₂ : relativeSL (k + 1) R I)
    (hlast : (A₂.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (Fin.last k) (Fin.last k) = 1) :
    ∃ A' : relativeSL k R I,
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₂ =
        PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL k A' := by
  let B₂ : GL (Fin k ⊕ Fin 1) R := finSumFinEquiv.symm.reindexGL R A₂.1.toGL
  let M₂ : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) R := B₂.val
  have hcast : ∀ i : Fin k, Fin.castAdd 1 i = i.castSucc := fun _ ↦ rfl
  have hinr0 : Fin.natAdd k (0 : Fin 1) = Fin.last k := by ext; simp
  have h22 : toBlocks₂₂ M₂ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simpa [M₂, B₂, Equiv.coe_reindexGL, toBlocks₂₂, hinr0] using hlast
  have h21_mem : ∀ (i : Fin 1) (j : Fin k), (-toBlocks₂₁ M₂) i j ∈ I := fun i j ↦ by
    rw [Subsingleton.elim i 0]
    have hm' : A₂.1.1 (Fin.last k) j.castSucc ∈ I := by
      simpa [Matrix.one_apply, (Fin.castSucc_lt_last j).ne.symm] using
        (mem_relativeSL_iff.mp A₂.2) (Fin.last k) j.castSucc
    rw [show (-toBlocks₂₁ M₂) 0 j = -A₂.1.1 (Fin.last k) j.castSucc by
      simp [M₂, B₂, Equiv.coe_reindexGL, toBlocks₂₁, hinr0, hcast]]
    exact I.neg_mem hm'
  have h12_mem : ∀ (i : Fin k) (j : Fin 1), (-toBlocks₁₂ M₂) i j ∈ I := fun i j ↦ by
    rw [Subsingleton.elim j 0]
    have hm' : A₂.1.1 i.castSucc (Fin.last k) ∈ I := by
      simpa [Matrix.one_apply, (Fin.castSucc_lt_last i).ne] using
        (mem_relativeSL_iff.mp A₂.2) i.castSucc (Fin.last k)
    rw [show (-toBlocks₁₂ M₂) i 0 = -A₂.1.1 i.castSucc (Fin.last k) by
      simp [M₂, B₂, Equiv.coe_reindexGL, toBlocks₁₂, hinr0, hcast]]
    exact I.neg_mem hm'
  let R₃ : GL (Fin (k + 1)) R := finSumFinEquiv.reindexGL R (lowerBlockGL (-toBlocks₂₁ M₂))
  let L₃ : GL (Fin (k + 1)) R := finSumFinEquiv.reindexGL R (upperBlockGL (-toBlocks₁₂ M₂))
  have hR₃ : R₃ ∈ relativeElementarySubgroup (k + 1) R I :=
    lowerBlockGL_mem_relativeElementarySubgroup h21_mem
  have hL₃ : L₃ ∈ relativeElementarySubgroup (k + 1) R I :=
    upperBlockGL_mem_relativeElementarySubgroup h12_mem
  let A₃ : relativeSL (k + 1) R I := A₂ * relativeSLOfMemRelativeElementary hR₃
  let A₄ : relativeSL (k + 1) R I := relativeSLOfMemRelativeElementary hL₃ * A₃
  have hmk₃ : PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₃ =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₂ :=
    mkSL_eq_of_toGL_mul_right_mem_relativeElementary hR₃ (by simp [A₃, Subgroup.coe_mul])
  have hmk₄ : PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₄ =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A₃ :=
    mkSL_eq_of_toGL_mul_left_mem_relativeElementary hL₃ (by simp [A₄, Subgroup.coe_mul])
  let Xmat : Matrix (Fin k) (Fin k) R := toBlocks₁₁ M₂ + toBlocks₁₂ M₂ * (-toBlocks₂₁ M₂)
  have hblock_eq : (upperBlockGL (-toBlocks₁₂ M₂) * B₂ * lowerBlockGL (-toBlocks₂₁ M₂) :
      GL (Fin k ⊕ Fin 1) R).val = fromBlocks Xmat 0 0 1 := by
    rw [Units.val_mul, Units.val_mul, coe_upperBlockGL, coe_lowerBlockGL]
    change fromBlocks 1 (-toBlocks₁₂ M₂) 0 1 * M₂ * fromBlocks 1 0 (-toBlocks₂₁ M₂) 1 =
      fromBlocks Xmat 0 0 1
    conv_lhs => rw [← fromBlocks_toBlocks M₂, h22]
    rw [fromBlocks_multiply, fromBlocks_multiply]; simp [Xmat]
  have hA₄_re : A₄.1.toGL = finSumFinEquiv.reindexGL R
      (upperBlockGL (-toBlocks₁₂ M₂) * B₂ * lowerBlockGL (-toBlocks₂₁ M₂)) := by
    have hB₂ : finSumFinEquiv.reindexGL R B₂ = A₂.1.toGL := by ext i j; simp [B₂]
    rw [show A₄.1.toGL = L₃ * A₂.1.toGL * R₃ by simp [A₄, A₃, Subgroup.coe_mul, mul_assoc],
      map_mul, map_mul, hB₂]
  have hdetX : Xmat.det = 1 := by
    have hd : (A₄.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R).det = 1 := A₄.1.prop
    have hv := congrArg Units.val hA₄_re; rw [Equiv.coe_reindexGL, hblock_eq] at hv
    change (A₄.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) = _ at hv
    rwa [hv, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one] at hd
  let A'_sl : Matrix.SpecialLinearGroup (Fin k) R := ⟨Xmat, hdetX⟩
  have hstab_eq : stabilizeSL (Nat.le_add_right k 1) A'_sl = A₄.1 := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_stabilizeSL, stabilizeGL_eq_reindexGL_fromBlocksGL, hA₄_re]; congr 1
    exact Units.ext (by rw [coe_fromBlocksGL, hblock_eq]; rfl)
  have hA'_mem : A'_sl ∈ relativeSL k R I := mem_relativeSL_iff.mpr fun i j ↦ by
    have hm := (mem_relativeSL_iff.mp A₄.2) i.castSucc j.castSucc; rw [← hstab_eq] at hm
    simpa [coe_stabilizeSL_apply, i.isLt, j.isLt, Matrix.one_apply] using hm
  let A' : relativeSL k R I := ⟨A'_sl, hA'_mem⟩
  have hA₄_stab : A₄ = stabilizeRelativeSL (Nat.le_add_right k 1) A' :=
    Subtype.ext (by rw [coe_stabilizeRelativeSL, hstab_eq])
  exact ⟨A', by
    rw [← hmk₃, ← hmk₄, hA₄_stab,
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_stabilizeRelativeSL]⟩
private lemma exists_mkSL_pred_of_hasStableRange {d k : ℕ} (hd : 1 ≤ d) [Ring.HasStableRange d R]
    (hdk : d ≤ k) {I : Ideal R} (A : relativeSL (k + 1) R I) :
    ∃ A' : relativeSL k R I,
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (k + 1) A =
        PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL k A' := by
  obtain ⟨A₁, u, hmk₁, h0, hu⟩ := step1_clear_zero_entry hd hdk A
  obtain ⟨A₂, hmk₂, hlast⟩ := step2_make_last_one (hd.trans hdk) A₁ u h0 hu
  obtain ⟨A', hmk'⟩ := step3_stabilize_of_last_one A₂ hlast
  exact ⟨A', by rw [← hmk₁, ← hmk₂, hmk']⟩

namespace RelativeSpecialK1
/-- **Relative Bass surjective stability**: over a commutative ring `R` satisfying
`Ring.HasStableRange d R` with `1 ≤ d`, the canonical homomorphism
`PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n : SLₙ(R, I) →* SK₁(R, I)` is surjective for
every `n ≥ d` and every ideal `I : Ideal R`. -/
theorem mkSL_surjective_of_hasStableRange {d n : ℕ} (hd : 1 ≤ d) [Ring.HasStableRange d R]
    (hdn : d ≤ n) (I : Ideal R) :
    Function.Surjective (PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (R := R) (I := I) n) := by
  have descend : ∀ (t : ℕ) (B : relativeSL (n + t) R I),
      ∃ A' : relativeSL n R I,
        PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (n + t) B =
          PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL n A' := by
    intro t; induction t with
    | zero => exact fun B ↦ ⟨B, rfl⟩
    | succ t ih =>
      intro B
      obtain ⟨B', hB'⟩ := exists_mkSL_pred_of_hasStableRange hd (hdn.trans (Nat.le_add_right n t)) B
      obtain ⟨A', hA'⟩ := ih B'; exact ⟨A', hB'.trans hA'⟩
  intro x; obtain ⟨m, B₀, rfl⟩ := PaperLib.Algebra.KTheory.RelativeSpecialK1.exists_mkSL x
  by_cases hmn : m ≤ n
  · exact ⟨stabilizeRelativeSL hmn B₀,
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_stabilizeRelativeSL hmn B₀⟩
  · obtain ⟨t, rfl⟩ : ∃ t, m = n + t := ⟨m - n, by omega⟩
    obtain ⟨A', hA'⟩ := descend t B₀; exact ⟨A', hA'.symm⟩
/-- Over a commutative ring `R` with Bass stable range at most `2`, `SL₂(R, I) →* SK₁(R, I)` is
surjective for every ideal `I : Ideal R`. -/
theorem mkSL_two_surjective_of_hasStableRange_two [Ring.HasStableRange 2 R] (I : Ideal R) :
    Function.Surjective (PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL (R := R) (I := I) 2) :=
  mkSL_surjective_of_hasStableRange (by decide : 1 ≤ 2) le_rfl I
variable (S) in
/-- Over any commutative ring `S` with Bass stable range at most `1`, `SK₁(S, I)` is trivial for
every ideal `I : Ideal S`. -/
instance instSubsingletonOfHasStableRangeOne [Ring.HasStableRange 1 S] (I : Ideal S) :
    Subsingleton (RelativeSpecialK1 S I) := by
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  obtain ⟨A, rfl⟩ := mkSL_surjective_of_hasStableRange le_rfl le_rfl I x
  have hA1 : A = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [Matrix.det_fin_one] using A.1.prop
  rw [hA1, map_one]
end RelativeSpecialK1

namespace SpecialK1
/-- **Absolute Bass surjective stability**: over a commutative ring `R` satisfying
`Ring.HasStableRange d R` with `1 ≤ d`, `PaperLib.Algebra.KTheory.SpecialK1.mkSL n : SLₙ(R) →*
SK₁(R)` is surjective for every `n ≥ d`. -/
theorem mkSL_surjective_of_hasStableRange {d n : ℕ} (hd : 1 ≤ d) [Ring.HasStableRange d R]
    (hdn : d ≤ n) :
    Function.Surjective (PaperLib.Algebra.KTheory.SpecialK1.mkSL (R := R) n) := fun y ↦ by
  obtain ⟨A, hA⟩ := RelativeSpecialK1.mkSL_surjective_of_hasStableRange hd hdn (⊤ : Ideal R)
    ((PaperLib.Algebra.KTheory.RelativeSpecialK1.topEquiv R).symm y)
  refine ⟨A.1, ?_⟩
  rw [← PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1_mkSL,
    ← PaperLib.Algebra.KTheory.RelativeSpecialK1.topEquiv_apply, hA, MulEquiv.apply_symm_apply]
/-- Over a commutative ring `R` with Bass stable range at most `2`, `SL₂(R) →* SK₁(R)` is
surjective. -/
theorem mkSL_two_surjective_of_hasStableRange_two [Ring.HasStableRange 2 R] :
    Function.Surjective (PaperLib.Algebra.KTheory.SpecialK1.mkSL (R := R) 2) :=
  mkSL_surjective_of_hasStableRange (by decide : 1 ≤ 2) le_rfl
/-- Surjective ring homomorphisms out of commutative rings of Bass stable range at most `2` induce
surjective homomorphisms on `SpecialK1`. -/
theorem map_surjective_of_hasStableRange_two [Ring.HasStableRange 2 R] {f : R →+* S}
    (hf : Function.Surjective f) : Function.Surjective (PaperLib.Algebra.KTheory.SpecialK1.map f) :=
  PaperLib.Algebra.KTheory.SpecialK1.map_surjective_of_forall_specialLinearGroup_surjective
    fun _ hn ↦ Matrix.SpecialLinearGroup.map_surjective_of_hasStableRange_two hf hn
variable (S) in
/-- **Bass's vanishing theorem for stable range `1`**: over any commutative ring `S` satisfying
`Ring.HasStableRange 1 S`, the special Whitehead group `SK₁(S)` is trivial. -/
instance instSubsingletonOfHasStableRangeOne [Ring.HasStableRange 1 S] :
    Subsingleton (SpecialK1 S) :=
  (PaperLib.Algebra.KTheory.RelativeSpecialK1.topEquiv S).symm.injective.subsingleton
variable (S) in
/-- Over any commutative Artinian ring `S`, `SpecialK1 S` is trivial. -/
theorem subsingleton_of_isArtinianRing [IsArtinianRing S] : Subsingleton (SpecialK1 S) :=
  have : Ring.HasStableRange 1 S := Ring.HasStableRange.one_of_isArtinianRing_noncomm; inferInstance
variable (S) in
/-- Over any finite commutative ring `S`, `SpecialK1 S` is trivial. -/
theorem subsingleton_of_finite [Finite S] : Subsingleton (SpecialK1 S) :=
  have : Ring.HasStableRange 1 S := Ring.HasStableRange.one_of_finite; inferInstance
end SpecialK1

/-- For every natural number `n : ℕ` (including `n = 0`, where `ZMod 0 = ℤ`), `SK₁(ZMod n)` is
trivial. -/
instance instSubsingletonSpecialK1ZMod (n : ℕ) : Subsingleton (SpecialK1 (ZMod n)) :=
  Nat.casesOn n (inferInstanceAs (Subsingleton (SpecialK1 ℤ))) fun m ↦
    SpecialK1.subsingleton_of_finite (ZMod (m + 1))
/-- Named theorem form of `instSubsingletonSpecialK1ZMod`: `SK₁(ZMod n)` is a `Subsingleton` for
every `n : ℕ`. -/
theorem SpecialK1.subsingleton_zmod (n : ℕ) : Subsingleton (SpecialK1 (ZMod n)) := inferInstance
end SurjectiveStability

/-! ## 2. Relative Mennicke symbols and bimultiplicativity -/

section MennickeSymbol
private def mkRelativeSL2 {R : Type*} [CommRing R] {I : Ideal R} (a b c d : R)
    (hdet : a * d - b * c = 1) (ha : a - 1 ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d - 1 ∈ I) :
    relativeSL 2 R I :=
  let M : Matrix.SpecialLinearGroup (Fin 2) R :=
    ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; simpa using hdet⟩
  ⟨M, mem_relativeSL_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      [simpa [M, Matrix.one_apply] using ha; simpa [M, Matrix.one_apply] using hb;
       simpa [M, Matrix.one_apply] using hc; simpa [M, Matrix.one_apply] using hd]⟩
/-- If `a - 1 ∈ I`, then `a ^ m - 1 ∈ I` for every `m : ℕ`. -/
theorem pow_sub_one_mem_ideal {R : Type*} [CommRing R] {I : Ideal R} {a : R} (ha : a - 1 ∈ I)
    (m : ℕ) : a ^ m - 1 ∈ I := by
  obtain ⟨t, ht⟩ : a - 1 ∣ a ^ m - 1 :=
    ⟨∑ i ∈ Finset.range m, a ^ i, by rw [mul_comm, geom_sum_mul]⟩
  rw [ht]; exact I.mul_mem_right t ha
private lemma mul_left_matrix_id {R : Type*} [CommRing R] {a b₁ b₂ x y : R}
    (hxy : a * x + (b₁ * b₂) * y = 1) :
    Matrix.of ![![(1 : R), 0, 0], ![0, 0, 1], ![0, -1, 0]] *
      ((1 + Matrix.single 2 1 (b₁ * y)) * Matrix.of ![![a, b₁, 0], ![-(b₂ * y), x, 0], ![0, 0, 1]] *
        (Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] *
          Matrix.of ![![a, b₂, 0], ![-(b₁ * y), x, 0], ![0, 0, 1]] *
          Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]])) *
      Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] *
      (1 + Matrix.single 0 2 b₁) * (1 + Matrix.single 2 1 (b₂ * x)) *
      (1 + Matrix.single 2 0 (-(b₂ * y))) =
      Matrix.of ![![a, b₁ * b₂, 0], ![-(b₁ * b₂ * y ^ 2), x * (1 + b₁ * b₂ * y), 0],
        ![0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, zero_mul, mul_zero, add_zero, zero_add,
      mul_one, one_mul, neg_mul, mul_neg, neg_neg, Fin.reduceEq, ↓reduceIte,
      and_self, and_false, false_and] <;> try ring1
  · linear_combination b₁ * b₂ * y ^ 2 * hxy
  · linear_combination -b₁ * b₂ * x * y * hxy
  · linear_combination -b₁ * y * hxy
  · linear_combination -b₂ * y * hxy
  · linear_combination x * b₂ * hxy
  · linear_combination hxy
private lemma mul_right_matrix_id {R : Type*} [CommRing R] {a₁ a₂ b c₁ d₁ c₂ d₂ : R}
    (hdet₁ : a₁ * d₁ - b * c₁ = 1) :
    Matrix.of ![![(1 : R), 0, 0], ![0, 1, 1], ![0, -1, 0]] *
      ((1 + Matrix.single 2 1 (d₂ - 1)) * Matrix.of ![![a₁, b, 0], ![c₁, d₁, 0], ![0, 0, 1]] *
        (Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] *
          Matrix.of ![![a₂, b, 0], ![c₂, d₂, 0], ![0, 0, 1]] *
          Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]]) *
        (1 + Matrix.single 1 2 (1 - a₁))) *
      Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 1]] =
      Matrix.of ![![a₁ * a₂, b, 0], ![c₂ + c₁ * a₂ * d₂, d₁ * d₂, 0], ![0, 0, 1]] *
        (1 + Matrix.single 2 0 (-(c₁ * a₂))) * (1 + Matrix.single 2 1 (1 - d₁)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, zero_mul, mul_zero, add_zero, zero_add,
      mul_one, one_mul, neg_mul, mul_neg, neg_neg, Fin.reduceEq, ↓reduceIte,
      and_self, and_false, false_and] <;> try ring1
  · linear_combination -d₂ * hdet₁
  · linear_combination -d₂ * hdet₁
  · linear_combination hdet₁
  · linear_combination hdet₁

namespace RelativeSpecialK1
section GeneralCommRing
variable {R S : Type*} [CommRing R] [CommRing S]
variable (R) in
/-- Canonical `2 × 2` completion in `relativeSL 2 R I` of a unimodular pair `(a, b)` satisfying
`a - 1 ∈ I`, `b ∈ I`, and `IsCoprime a b`: choosing `u * a + v * b = 1`, its second row is
`(-(v * (1 - a)), u + v * b)`. -/
def mennickeMatrix (I : Ideal R) {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) : relativeSL 2 R I :=
  let u := hcop.choose; let v := hcop.choose_spec.choose
  have huv : u * a + v * b = 1 := hcop.choose_spec.choose_spec
  mkRelativeSL2 a b (-(v * (1 - a))) (u + v * b) (by linear_combination huv) ha hb
    (by rw [show -(v * (1 - a)) = v * (a - 1) by ring]; exact I.mul_mem_left v ha)
    (by rw [show (u + v * b) - 1 = (-u) * (a - 1) by linear_combination huv]
        exact I.mul_mem_left (-u) ha)
@[simp, grind =] theorem coe_mennickeMatrix_zero_zero (I : Ideal R) {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) :
    ((mennickeMatrix R I ha hb hcop).1 : Matrix (Fin 2) (Fin 2) R) 0 0 = a := by rfl
@[simp, grind =] theorem coe_mennickeMatrix_zero_one (I : Ideal R) {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) :
    ((mennickeMatrix R I ha hb hcop).1 : Matrix (Fin 2) (Fin 2) R) 0 1 = b := by rfl
variable (R) in
/-- The **relative Mennicke symbol** `[b, a] ∈ RelativeSpecialK1 R I` attached to `a, b : R` with
`a - 1 ∈ I`, `b ∈ I`, and `IsCoprime a b`, defined as the class of a `2 × 2` matrix in
`relativeSL 2 R I` with first row `(a, b)`. In Bass–Milnor–Serre conventions, `b ∈ I` is the first
(left) slot and `a ≡ 1 (mod I)` is the second (right) slot. -/
def mennickeSymbol (I : Ideal R) {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) : RelativeSpecialK1 R I :=
  PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL 2 (mennickeMatrix R I ha hb hcop)
variable (R) in
/-- Definitional unfolding of `RelativeSpecialK1.mennickeSymbol`. -/
theorem mennickeSymbol_def (I : Ideal R) {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) :
    mennickeSymbol R I ha hb hcop =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL 2 (mennickeMatrix R I ha hb hcop) := by
  rfl
/-- Uniqueness of the `SL₂(R, I)` completion: every `A : relativeSL 2 R I` with `(0, 0)`-entry `a`
and `(0, 1)`-entry `b` represents `mennickeSymbol R I ha hb hcop` in `RelativeSpecialK1 R I`. -/
theorem mennickeSymbol_eq_mkSL_two {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) (A : relativeSL 2 R I)
    (h0 : (A.1 : Matrix (Fin 2) (Fin 2) R) 0 0 = a)
    (h1 : (A.1 : Matrix (Fin 2) (Fin 2) R) 0 1 = b) :
    mennickeSymbol R I ha hb hcop = PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL 2 A := by
  let M : relativeSL 2 R I := mennickeMatrix R I ha hb hcop
  let Amat : Matrix (Fin 2) (Fin 2) R := A.1.1
  let Mmat : Matrix (Fin 2) (Fin 2) R := M.1.1
  have hA0 : Amat 0 0 = a := h0; have hA1 : Amat 0 1 = b := h1
  have hM0 : Mmat 0 0 = a := rfl; have hM1 : Mmat 0 1 = b := rfl
  have hdetA : a * Amat 1 1 - b * Amat 1 0 = 1 := by
    have hd : Amat.det = 1 := A.1.prop; rw [Matrix.det_fin_two, hA0, hA1] at hd; exact hd
  have hdetM : a * Mmat 1 1 - b * Mmat 1 0 = 1 := by
    have hd : Mmat.det = 1 := M.1.prop; rw [Matrix.det_fin_two, hM0, hM1] at hd; exact hd
  let t : R := Amat 1 0 * Mmat 1 1 - Amat 1 1 * Mmat 1 0
  have ht : t ∈ I := I.sub_mem
    (I.mul_mem_right _ (by simpa [Amat, Matrix.one_apply] using (mem_relativeSL_iff.mp A.2) 1 0))
    (I.mul_mem_left _ (by simpa [Mmat, Matrix.one_apply] using (mem_relativeSL_iff.mp M.2) 1 0))
  have hmat : Amat = (1 + Matrix.single (1 : Fin 2) 0 t) * Mmat := by
    ext i j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp [hA0, hM0]
    · simp [hA1, hM1]
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.single_apply, true_and,
        zero_ne_one, ↓reduceIte, zero_mul, add_zero, hM0, t]
      linear_combination -Amat 1 0 * hdetM + Mmat 1 0 * hdetA
    · simp only [Fin.mk_one, Fin.isValue, Matrix.single_apply, true_and,
        zero_ne_one, ↓reduceIte, zero_mul, add_zero, hM1, t]
      linear_combination Mmat 1 1 * hdetA - Amat 1 1 * hdetM
  have hfac : A.1.toGL = transvectionUnit (by decide : (1 : Fin 2) ≠ 0) t * M.1.toGL :=
    Units.ext (by simpa [Amat, Mmat, Units.val_mul, coe_transvectionUnit_eq_one_add_single]
      using hmat)
  exact (mkSL_eq_of_toGL_mul_left_mem_relativeElementary
    (transvectionUnit_mem_relativeElementarySubgroup (by decide : (1 : Fin 2) ≠ 0) ht) hfac).symm
/-- Congruence of `mennickeSymbol` in `(a, b)` (and proof irrelevance in `ha, hb, hcop`). -/
theorem mennickeSymbol_congr {I : Ideal R} {a a' b b' : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b)
    (ha' : a' - 1 ∈ I) (hb' : b' ∈ I) (hcop' : IsCoprime a' b')
    (haa' : a = a') (hbb' : b = b') :
    mennickeSymbol R I ha hb hcop = mennickeSymbol R I ha' hb' hcop' := by
  subst haa'; subst hbb'
  exact mennickeSymbol_eq_mkSL_two ha hb hcop (mennickeMatrix R I ha' hb' hcop') rfl rfl
/-- Over a commutative ring `R` of Bass stable range at most `2`, every element of
`RelativeSpecialK1 R I` is represented by a relative Mennicke symbol. -/
theorem mennickeSymbol_surjective_of_hasStableRange_two [Ring.HasStableRange 2 R] (I : Ideal R)
    (x : RelativeSpecialK1 R I) :
    ∃ (a b : R) (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b),
      mennickeSymbol R I ha hb hcop = x := by
  obtain ⟨A, rfl⟩ := mkSL_two_surjective_of_hasStableRange_two I x
  let a : R := A.1.1 0 0; let b : R := A.1.1 0 1
  have ha : a - 1 ∈ I := by simpa [a, Matrix.one_apply] using (mem_relativeSL_iff.mp A.2) 0 0
  have hb : b ∈ I := by simpa [b, Matrix.one_apply] using (mem_relativeSL_iff.mp A.2) 0 1
  have hcop : IsCoprime a b := by
    have hd := A.1.prop; rw [Matrix.det_fin_two] at hd
    exact ⟨A.1.1 1 1, -A.1.1 1 0, by dsimp only [a, b]; linear_combination hd⟩
  exact ⟨a, b, ha, hb, hcop, mennickeSymbol_eq_mkSL_two ha hb hcop A rfl rfl⟩
/-- Functoriality of `mennickeSymbol` along `f : R →+* S` with `I.map f ≤ J`. -/
@[simp, grind =] theorem map_mennickeSymbol {I : Ideal R} {J : Ideal S} (f : R →+* S)
    (hIJ : I.map f ≤ J) {a b : R} (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) :
    PaperLib.Algebra.KTheory.RelativeSpecialK1.map f hIJ (mennickeSymbol R I ha hb hcop) =
      mennickeSymbol S J
        (by have hmem : f (a - 1) ∈ J := hIJ (Ideal.mem_map_of_mem f ha)
            rwa [map_sub, map_one] at hmem)
        (hIJ (Ideal.mem_map_of_mem f hb)) (hcop.map f) := by
  rw [mennickeSymbol_def, PaperLib.Algebra.KTheory.RelativeSpecialK1.map_mkSL]
  refine (mennickeSymbol_eq_mkSL_two _ _ _
    (mapRelativeSL 2 f hIJ (mennickeMatrix R I ha hb hcop)) ?_ ?_).symm
  · rw [coe_mapRelativeSL]; change f ((mennickeMatrix R I ha hb hcop).1.1 0 0) = f a
    rw [coe_mennickeMatrix_zero_zero]
  · rw [coe_mapRelativeSL]; change f ((mennickeMatrix R I ha hb hcop).1.1 0 1) = f b
    rw [coe_mennickeMatrix_zero_one]
/-- Normalization `[b, 1] = 1` in `RelativeSpecialK1 R I` for every `b ∈ I`. -/
@[simp, grind =] theorem mennickeSymbol_one_right {I : Ideal R} {b : R} (hb : b ∈ I) :
    mennickeSymbol R I (by simp : (1 : R) - 1 ∈ I) hb isCoprime_one_left = 1 := by
  let g := transvectionUnit (by decide : (0 : Fin 2) ≠ 1) b
  have hg : g ∈ relativeElementarySubgroup 2 R I :=
    transvectionUnit_mem_relativeElementarySubgroup _ hb
  rw [mennickeSymbol_eq_mkSL_two _ hb isCoprime_one_left (relativeSLOfMemRelativeElementary hg)
    (by change g.val 0 0 = 1; simp [g, coe_transvectionUnit_eq_one_add_single])
    (by change g.val 0 1 = b; simp [g, coe_transvectionUnit_eq_one_add_single])]
  exact mkSL_relativeSLOfMemRelativeElementary hg
/-- Equality-form variant of `mennickeSymbol_one_right`: if `a = 1`, `[b, a] = 1`. -/
theorem mennickeSymbol_eq_one_of_right_eq_one {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) (ha1 : a = 1) :
    mennickeSymbol R I ha hb hcop = 1 := by
  rw [mennickeSymbol_congr ha hb hcop (by simp) hb isCoprime_one_left ha1 rfl,
    mennickeSymbol_one_right]
/-- Normalization `[0, a] = 1` in `RelativeSpecialK1 R I` for every `a` with `a - 1 ∈ I` and
`IsCoprime a 0` (by the relative Whitehead lemma for `1 × 1` units congruent to `1` mod `I`). -/
@[simp, grind =] theorem mennickeSymbol_zero_left {I : Ideal R} {a : R}
    (ha : a - 1 ∈ I) (hcop : IsCoprime a 0) :
    mennickeSymbol R I ha I.zero_mem hcop = 1 := by
  have ⟨u, _, huv⟩ := hcop; have hua : u * a = 1 := by simpa using huv
  let uUnit : Rˣ := ⟨a, u, mul_comm u a ▸ hua, hua⟩; let u₁ : GL (Fin 1) R := glOfUnits R uUnit
  have hu₁_map : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u₁ = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [Matrix.GeneralLinearGroup.map, u₁, uUnit] using
      Ideal.Quotient.eq.mpr (by simpa using ha : a - 1 ∈ I)
  have hmem : finSumFinEquiv.reindexGL R (fromBlocksGL (u₁, u₁⁻¹)) ∈
      relativeElementarySubgroup 2 R I :=
    reindexGL_fromBlocksGL_inv_mem_relativeElementarySubgroup hu₁_map
  let A : relativeSL 2 R I := relativeSLOfMemRelativeElementary hmem
  have hsymm0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have hsymm1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  have hA0 : A.1.1 0 0 = a := by
    change (finSumFinEquiv.reindexGL R (fromBlocksGL (u₁, u₁⁻¹))).val (0 : Fin (1 + 1))
      (0 : Fin (1 + 1)) = a; simp [Equiv.coe_reindexGL, hsymm0, u₁, uUnit]
  have hA1 : A.1.1 0 1 = 0 := by
    change (finSumFinEquiv.reindexGL R (fromBlocksGL (u₁, u₁⁻¹))).val (0 : Fin (1 + 1))
      (1 : Fin (1 + 1)) = 0; simp [Equiv.coe_reindexGL, hsymm0, hsymm1]
  rw [mennickeSymbol_eq_mkSL_two ha I.zero_mem hcop A hA0 hA1]
  exact mkSL_relativeSLOfMemRelativeElementary hmem
/-- Equality-form variant of `mennickeSymbol_zero_left`: if `b = 0`, `[b, a] = 1`. -/
theorem mennickeSymbol_eq_one_of_left_eq_zero {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) (hb0 : b = 0) :
    mennickeSymbol R I ha hb hcop = 1 := by
  have hcop0 : IsCoprime a 0 := hb0 ▸ hcop
  rw [mennickeSymbol_congr ha hb hcop ha I.zero_mem hcop0 rfl hb0, mennickeSymbol_zero_left]
/-- **Right-slot shift invariance**: for *every* `t : R`, shifting `a ↦ a + t * b` preserves
`mennickeSymbol` (via `GL₂(R)`-conjugation by `e_{1, 0}(-t)`). -/
theorem mennickeSymbol_add_mul_right {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) (t : R) :
    mennickeSymbol R I
      (show (a + t * b) - 1 ∈ I by
        rw [show (a + t * b) - 1 = (a - 1) + t * b by ring]
        exact I.add_mem ha (I.mul_mem_left t hb))
      hb (let ⟨u, v, huv⟩ := hcop; ⟨u, v - u * t, by linear_combination huv⟩) =
      mennickeSymbol R I ha hb hcop := by
  let M : relativeSL 2 R I := mennickeMatrix R I ha hb hcop
  have hM0 : M.1.1 0 0 = a := rfl; have hM1 : M.1.1 0 1 = b := rfl
  let g : GL (Fin 2) R := transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (-t)
  let B : relativeSL 2 R I := conjRelativeSL g M
  have hg_inv : g⁻¹ = transvectionUnit (by decide : (1 : Fin 2) ≠ 0) t :=
    inv_eq_of_mul_eq_one_right
      (by rw [← transvectionUnit_add, neg_add_cancel, transvectionUnit_zero])
  have hB_mat : B.1.1 = g.val * M.1.1 * (g⁻¹).val :=
    congrArg Units.val (toGL_coe_conjRelativeSL g M)
  have hB0 : B.1.1 0 0 = a + t * b := by
    rw [hB_mat, hg_inv]
    simp only [g, coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, zero_ne_one,
      one_ne_zero, and_self, false_and, ↓reduceIte, hM0, hM1]; ring
  have hB1 : B.1.1 0 1 = b := by
    rw [hB_mat, hg_inv]
    simp only [g, coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, zero_ne_one,
      one_ne_zero, and_false, false_and, ↓reduceIte, hM0, hM1]; ring
  rw [mennickeSymbol_eq_mkSL_two _ hb _ B hB0 hB1]
  exact PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_conjRelativeSL 2 g M
/-- Congruence form of `mennickeSymbol_add_mul_right`: if `b ∣ a' - a`, then
`[b, a'] = [b, a]`. -/
theorem mennickeSymbol_congr_right {I : Ideal R} {a a' b : R}
    (ha : a - 1 ∈ I) (ha' : a' - 1 ∈ I) (hb : b ∈ I)
    (hcop : IsCoprime a b) (hcop' : IsCoprime a' b) (hdvd : b ∣ a' - a) :
    mennickeSymbol R I ha' hb hcop' = mennickeSymbol R I ha hb hcop := by
  obtain ⟨t, ht⟩ := hdvd
  have ha'_eq : a' = a + t * b := by linear_combination ht
  rw [mennickeSymbol_congr ha' hb hcop' (show (a + t * b) - 1 ∈ I by rw [← ha'_eq]; exact ha') hb
    (let ⟨u, v, huv⟩ := hcop; ⟨u, v - u * t, by linear_combination huv⟩) ha'_eq rfl]
  exact mennickeSymbol_add_mul_right ha hb hcop t
/-- **Left-slot shift invariance**: for every `s ∈ I`, shifting `b ↦ b + s * a` preserves
`mennickeSymbol` (via right multiplication by `e_{0, 1}(s) ∈ E₂(R, I)`). -/
theorem mennickeSymbol_add_mul_left {I : Ideal R} {a b s : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) (hs : s ∈ I) :
    mennickeSymbol R I ha (I.add_mem hb (I.mul_mem_right a hs))
      (let ⟨u, v, huv⟩ := hcop; ⟨u - v * s, v, by linear_combination huv⟩) =
      mennickeSymbol R I ha hb hcop := by
  let M : relativeSL 2 R I := mennickeMatrix R I ha hb hcop
  have hM0 : M.1.1 0 0 = a := rfl; have hM1 : M.1.1 0 1 = b := rfl
  have hg : transvectionUnit (by decide : (0 : Fin 2) ≠ 1) s ∈ relativeElementarySubgroup 2 R I :=
    transvectionUnit_mem_relativeElementarySubgroup (by decide : (0 : Fin 2) ≠ 1) hs
  let B : relativeSL 2 R I := M * relativeSLOfMemRelativeElementary hg
  have hB0 : B.1.1 0 0 = a := by
    change (M.1.1 * (transvectionUnit (by decide : (0 : Fin 2) ≠ 1) s).val) 0 0 = a
    simp only [coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue,
      one_ne_zero, and_false, ↓reduceIte, hM0, hM1]; ring
  have hB1 : B.1.1 0 1 = b + s * a := by
    change (M.1.1 * (transvectionUnit (by decide : (0 : Fin 2) ≠ 1) s).val) 0 1 = b + s * a
    simp only [coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, zero_ne_one,
      and_self, false_and, ↓reduceIte, hM0, hM1]; ring
  rw [mennickeSymbol_eq_mkSL_two ha _ _ B hB0 hB1]
  exact mkSL_eq_of_toGL_mul_right_mem_relativeElementary (A := M) (B := B) hg
    (by simp [B, Subgroup.coe_mul])
variable (R) in
private def perm12GL : GL (Fin 3) R where
  val := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]]
  inv := Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
variable (R) in
private def cycle012GL : GL (Fin 3) R where
  val := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  inv := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
variable (R) in
private def shearWeyl12GL : GL (Fin 3) R where
  val := Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, -1, 0]]
  inv := Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
private lemma coe_stabilizeRelativeSL_two_three {I : Ideal R} (A : relativeSL 2 R I) :
    (stabilizeRelativeSL (by decide : 2 ≤ 3) A).1.1 =
      Matrix.of ![![A.1.1 0 0, A.1.1 0 1, 0], ![A.1.1 1 0, A.1.1 1 1, 0], ![0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_stabilizeRelativeSL, coe_stabilizeSL_apply]
private def relTransv3 {I : Ideal R} {i j : Fin 3} (hij : i ≠ j) {c : R} (hc : c ∈ I) :
    relativeSL 3 R I :=
  relativeSLOfMemRelativeElementary (transvectionUnit_mem_relativeElementarySubgroup hij hc)
@[simp] private lemma toGL_relTransv3 {I : Ideal R} {i j : Fin 3} (hij : i ≠ j) {c : R}
    (hc : c ∈ I) : (relTransv3 hij hc).1.toGL = transvectionUnit hij c := Units.ext rfl
@[simp] private lemma mkSL_relTransv3 {I : Ideal R} {i j : Fin 3} (hij : i ≠ j) {c : R}
    (hc : c ∈ I) : PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL 3 (relTransv3 hij hc) = 1 :=
  mkSL_relativeSLOfMemRelativeElementary _
/-- **First-slot multiplicativity** of relative Mennicke symbols over arbitrary commutative rings:
`[b₁, a] * [b₂, a] = [b₁ * b₂, a]`. -/
theorem mennickeSymbol_mul_left {I : Ideal R} {a b₁ b₂ : R}
    (ha : a - 1 ∈ I) (hb₁ : b₁ ∈ I) (hb₂ : b₂ ∈ I)
    (hcop₁ : IsCoprime a b₁) (hcop₂ : IsCoprime a b₂) :
    mennickeSymbol R I ha hb₁ hcop₁ * mennickeSymbol R I ha hb₂ hcop₂ =
      mennickeSymbol R I ha (I.mul_mem_left b₁ hb₂) (hcop₁.mul_right hcop₂) := by
  have ⟨u, v, huv⟩ := hcop₁.mul_right hcop₂
  let x : R := u + v * (b₁ * b₂); let y : R := v * (1 - a)
  have hxy : a * x + (b₁ * b₂) * y = 1 := by dsimp only [x, y]; linear_combination huv
  have hx1 : x - 1 ∈ I := by
    rw [show x - 1 = (-u) * (a - 1) by dsimp only [x]; linear_combination huv]
    exact I.mul_mem_left (-u) ha
  have hyI : y ∈ I := by
    rw [show y = (-v) * (a - 1) by dsimp only [y]; ring]; exact I.mul_mem_left (-v) ha
  let A₁ := mkRelativeSL2 a b₁ (-(b₂ * y)) x (by linear_combination hxy) ha hb₁
    (I.neg_mem (I.mul_mem_left b₂ hyI)) hx1
  let A₂ := mkRelativeSL2 a b₂ (-(b₁ * y)) x (by linear_combination hxy) ha hb₂
    (I.neg_mem (I.mul_mem_left b₁ hyI)) hx1
  let A₁₂ := mkRelativeSL2 a (b₁ * b₂) (-(b₁ * b₂ * y ^ 2)) (x * (1 + b₁ * b₂ * y))
    (by linear_combination (1 + b₁ * b₂ * y) * hxy) ha (I.mul_mem_left b₁ hb₂)
    (I.neg_mem (I.mul_mem_right (y ^ 2) (I.mul_mem_left b₁ hb₂)))
    (by rw [show x * (1 + b₁ * b₂ * y) - 1 = (x - 1) + x * (b₁ * b₂) * y by ring]
        exact I.add_mem hx1 (I.mul_mem_left (x * (b₁ * b₂)) hyI))
  let M₁ := stabilizeRelativeSL (by decide : 2 ≤ 3) A₁
  let M₂ := stabilizeRelativeSL (by decide : 2 ≤ 3) A₂
  let M₂' := conjRelativeSL (cycle012GL R)⁻¹ M₂
  let B' := stabilizeRelativeSL (by decide : 2 ≤ 3) A₁₂
  let E₁ := relTransv3 (by decide : (2 : Fin 3) ≠ 1) (I.mul_mem_right y hb₁)
  let E₂ := relTransv3 (by decide : (0 : Fin 3) ≠ 2) hb₁
  let E₃ := relTransv3 (by decide : (2 : Fin 3) ≠ 1) (I.mul_mem_right x hb₂)
  let E₄ := relTransv3 (by decide : (2 : Fin 3) ≠ 0) (I.neg_mem (I.mul_mem_right y hb₂))
  have hid : conjRelativeSL (perm12GL R) (E₁ * M₁ * M₂') * E₂ * E₃ * E₄ = B' := by
    apply Subtype.ext; apply Matrix.SpecialLinearGroup.toGL_injective; apply Units.ext
    have hval : (conjRelativeSL (perm12GL R) (E₁ * M₁ * M₂') * E₂ * E₃ * E₄).1.toGL.val =
        (perm12GL R).val * ((1 + Matrix.single 2 1 (b₁ * y)) * M₁.1.1 *
          ((cycle012GL R)⁻¹.val * M₂.1.1 * (cycle012GL R).val)) * (perm12GL R)⁻¹.val *
          (1 + Matrix.single 0 2 b₁) * (1 + Matrix.single 2 1 (b₂ * x)) *
          (1 + Matrix.single 2 0 (-(b₂ * y))) := by
      simp only [M₂', E₁, E₂, E₃, E₄, Subgroup.coe_mul, map_mul, toGL_coe_conjRelativeSL, inv_inv,
        toGL_relTransv3, Units.val_mul, coe_transvectionUnit_eq_one_add_single, mul_assoc]; rfl
    change (conjRelativeSL (perm12GL R) (E₁ * M₁ * M₂') * E₂ * E₃ * E₄).1.toGL.val = B'.1.1
    rw [hval, coe_stabilizeRelativeSL_two_three A₁, coe_stabilizeRelativeSL_two_three A₂,
      coe_stabilizeRelativeSL_two_three A₁₂]; exact mul_left_matrix_id hxy
  have hmk := congrArg (PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL 3) hid
  simp only [map_mul, PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_conjRelativeSL, E₁, E₂, E₃,
    E₄, mkSL_relTransv3, one_mul, mul_one, M₂', M₁, M₂, B',
    PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_stabilizeRelativeSL] at hmk
  rw [mennickeSymbol_eq_mkSL_two ha hb₁ hcop₁ A₁ rfl rfl,
    mennickeSymbol_eq_mkSL_two ha hb₂ hcop₂ A₂ rfl rfl,
    mennickeSymbol_eq_mkSL_two ha (I.mul_mem_left b₁ hb₂) (hcop₁.mul_right hcop₂) A₁₂ rfl rfl, hmk]
/-- **Second-slot multiplicativity** of relative Mennicke symbols over arbitrary commutative rings:
`[b, a₁] * [b, a₂] = [b, a₁ * a₂]`. -/
theorem mennickeSymbol_mul_right {I : Ideal R} {a₁ a₂ b : R}
    (ha₁ : a₁ - 1 ∈ I) (ha₂ : a₂ - 1 ∈ I) (hb : b ∈ I)
    (hcop₁ : IsCoprime a₁ b) (hcop₂ : IsCoprime a₂ b) :
    mennickeSymbol R I ha₁ hb hcop₁ * mennickeSymbol R I ha₂ hb hcop₂ =
      mennickeSymbol R I
        (show a₁ * a₂ - 1 ∈ I by
          rw [show a₁ * a₂ - 1 = (a₁ - 1) * a₂ + (a₂ - 1) by ring]
          exact I.add_mem (I.mul_mem_right a₂ ha₁) ha₂)
        hb (hcop₁.mul_left hcop₂) := by
  let A₁ : relativeSL 2 R I := mennickeMatrix R I ha₁ hb hcop₁
  let A₂ : relativeSL 2 R I := mennickeMatrix R I ha₂ hb hcop₂
  let c₁ : R := A₁.1.1 1 0; let d₁ : R := A₁.1.1 1 1
  let c₂ : R := A₂.1.1 1 0; let d₂ : R := A₂.1.1 1 1
  have hA₁00 : A₁.1.1 0 0 = a₁ := rfl; have hA₁01 : A₁.1.1 0 1 = b := rfl
  have hA₂00 : A₂.1.1 0 0 = a₂ := rfl; have hA₂01 : A₂.1.1 0 1 = b := rfl
  have hdet₁ : a₁ * d₁ - b * c₁ = 1 := by
    have hd := A₁.1.prop; rw [Matrix.det_fin_two, hA₁00, hA₁01] at hd; exact hd
  have hdet₂ : a₂ * d₂ - b * c₂ = 1 := by
    have hd := A₂.1.prop; rw [Matrix.det_fin_two, hA₂00, hA₂01] at hd; exact hd
  have hc₁ : c₁ ∈ I := by simpa [c₁, Matrix.one_apply] using (mem_relativeSL_iff.mp A₁.2) 1 0
  have hd₁ : d₁ - 1 ∈ I := by simpa [d₁, Matrix.one_apply] using (mem_relativeSL_iff.mp A₁.2) 1 1
  have hc₂ : c₂ ∈ I := by simpa [c₂, Matrix.one_apply] using (mem_relativeSL_iff.mp A₂.2) 1 0
  have hd₂ : d₂ - 1 ∈ I := by simpa [d₂, Matrix.one_apply] using (mem_relativeSL_iff.mp A₂.2) 1 1
  have ha₁₂ : a₁ * a₂ - 1 ∈ I := by
    rw [show a₁ * a₂ - 1 = (a₁ - 1) * a₂ + (a₂ - 1) by ring]
    exact I.add_mem (I.mul_mem_right a₂ ha₁) ha₂
  let A₁₂ := mkRelativeSL2 (a₁ * a₂) b (c₂ + c₁ * a₂ * d₂) (d₁ * d₂)
    (by linear_combination a₂ * d₂ * hdet₁ + hdet₂) ha₁₂ hb
    (I.add_mem hc₂ (I.mul_mem_right d₂ (I.mul_mem_right a₂ hc₁)))
    (by rw [show d₁ * d₂ - 1 = (d₁ - 1) * d₂ + (d₂ - 1) by ring]
        exact I.add_mem (I.mul_mem_right d₂ hd₁) hd₂)
  let B₁ := stabilizeRelativeSL (by decide : 2 ≤ 3) A₁
  let M₂ := stabilizeRelativeSL (by decide : 2 ≤ 3) A₂
  let B₂ := conjRelativeSL (perm12GL R)⁻¹ M₂
  let M₁₂ := stabilizeRelativeSL (by decide : 2 ≤ 3) A₁₂
  let F₁ := relTransv3 (by decide : (2 : Fin 3) ≠ 1) hd₂
  let F₂ := relTransv3 (by decide : (1 : Fin 3) ≠ 2)
    (by simpa [sub_eq_add_neg] using I.neg_mem ha₁ : 1 - a₁ ∈ I)
  let F₃ := relTransv3 (by decide : (2 : Fin 3) ≠ 0) (I.neg_mem (I.mul_mem_right a₂ hc₁))
  let F₄ := relTransv3 (by decide : (2 : Fin 3) ≠ 1)
    (by simpa [sub_eq_add_neg] using I.neg_mem hd₁ : 1 - d₁ ∈ I)
  have hid : conjRelativeSL (shearWeyl12GL R) (F₁ * B₁ * B₂ * F₂) = M₁₂ * F₃ * F₄ := by
    apply Subtype.ext; apply Matrix.SpecialLinearGroup.toGL_injective; apply Units.ext
    have hvalL : (conjRelativeSL (shearWeyl12GL R) (F₁ * B₁ * B₂ * F₂)).1.toGL.val =
        (shearWeyl12GL R).val * ((1 + Matrix.single 2 1 (d₂ - 1)) * B₁.1.1 *
          ((perm12GL R)⁻¹.val * M₂.1.1 * (perm12GL R).val) *
          (1 + Matrix.single 1 2 (1 - a₁))) * (shearWeyl12GL R)⁻¹.val := by
      simp only [B₂, F₁, F₂, Subgroup.coe_mul, map_mul, toGL_coe_conjRelativeSL, inv_inv,
        toGL_relTransv3, Units.val_mul, coe_transvectionUnit_eq_one_add_single, mul_assoc]; rfl
    have hvalR : (M₁₂ * F₃ * F₄).1.toGL.val =
        M₁₂.1.1 * (1 + Matrix.single 2 0 (-(c₁ * a₂))) * (1 + Matrix.single 2 1 (1 - d₁)) := by
      simp only [F₃, F₄, Subgroup.coe_mul, map_mul, toGL_relTransv3, Units.val_mul,
        coe_transvectionUnit_eq_one_add_single, mul_assoc]; rfl
    change (conjRelativeSL (shearWeyl12GL R) (F₁ * B₁ * B₂ * F₂)).1.toGL.val =
      (M₁₂ * F₃ * F₄).1.toGL.val
    rw [hvalL, hvalR, coe_stabilizeRelativeSL_two_three A₁, coe_stabilizeRelativeSL_two_three A₂,
      coe_stabilizeRelativeSL_two_three A₁₂, hA₁00, hA₁01, hA₂00, hA₂01]
    exact mul_right_matrix_id hdet₁
  have hmk := congrArg (PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL 3) hid
  simp only [map_mul, PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_conjRelativeSL, F₁, F₂, F₃,
    F₄, mkSL_relTransv3, one_mul, mul_one, B₂, B₁, M₂, M₁₂,
    PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL_stabilizeRelativeSL] at hmk
  rw [mennickeSymbol_def, mennickeSymbol_def,
    mennickeSymbol_eq_mkSL_two ha₁₂ hb (hcop₁.mul_left hcop₂) A₁₂ rfl rfl]; exact hmk
/-- Power rule in the first slot: for `1 ≤ m`, `[b ^ m, a] = [b, a] ^ m`. -/
theorem mennickeSymbol_pow_left {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) {m : ℕ} (hm : 1 ≤ m) :
    mennickeSymbol R I ha (I.pow_mem_of_mem hb m hm) (hcop.pow_right : IsCoprime a (b ^ m)) =
      (mennickeSymbol R I ha hb hcop) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one (mennickeSymbol R I ha hb hcop)]
      exact mennickeSymbol_congr ha _ _ ha hb hcop rfl (pow_one b)
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hbk : b ^ (k + 1) ∈ I := I.pow_mem_of_mem hb (k + 1) hk1
      have hcopk : IsCoprime a (b ^ (k + 1)) := hcop.pow_right
      have hcongr : mennickeSymbol R I ha (I.pow_mem_of_mem hb (k + 1 + 1) hm)
            (hcop.pow_right : IsCoprime a (b ^ (k + 1 + 1))) =
          mennickeSymbol R I ha (I.mul_mem_left (b ^ (k + 1)) hb) (hcopk.mul_right hcop) :=
        mennickeSymbol_congr ha _ _ ha _ _ rfl (pow_succ b (k + 1))
      rw [hcongr, ← mennickeSymbol_mul_left ha hbk hb hcopk hcop, ih hk1,
        pow_succ (mennickeSymbol R I ha hb hcop) (k + 1)]
/-- Power rule in the second slot: for every `m : ℕ`, `[b, a ^ m] = [b, a] ^ m`. -/
theorem mennickeSymbol_pow_right {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) (m : ℕ) :
    mennickeSymbol R I (pow_sub_one_mem_ideal ha m) hb (hcop.pow_left : IsCoprime (a ^ m) b) =
      (mennickeSymbol R I ha hb hcop) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero (mennickeSymbol R I ha hb hcop)]
    exact mennickeSymbol_eq_one_of_right_eq_one _ hb _ (pow_zero a)
  | succ m ih =>
    have hcop_pow : IsCoprime (a ^ m) b := hcop.pow_left
    have ha_mul : a ^ m * a - 1 ∈ I := by
      rw [show a ^ m * a - 1 = (a ^ m - 1) * a + (a - 1) by ring]
      exact I.add_mem (I.mul_mem_right a (pow_sub_one_mem_ideal ha m)) ha
    have hcongr : mennickeSymbol R I (pow_sub_one_mem_ideal ha (m + 1)) hb
          (hcop.pow_left : IsCoprime (a ^ (m + 1)) b) =
        mennickeSymbol R I ha_mul hb (hcop_pow.mul_left hcop) :=
      mennickeSymbol_congr _ hb _ _ hb _ (pow_succ a m) rfl
    rw [hcongr, ← mennickeSymbol_mul_right (pow_sub_one_mem_ideal ha m) ha hb hcop_pow hcop,
      pow_succ (mennickeSymbol R I ha hb hcop) m, ← ih]
end GeneralCommRing
end RelativeSpecialK1
end MennickeSymbol

/-! ## 3. Mennicke's theorem (`SK₁(ℤ, I) = 1`), `K₂(ℤ) ↠ K₂(ℤ/nℤ)`, and `ℤ/nℤ` quotients -/

section MennickeInt
private abbrev spanNat (n : ℕ) : Ideal ℤ := Ideal.span {(n : ℤ)}
private lemma isCoprime_of_mem_spanNat {n : ℕ} {a : ℤ} (ha : a - 1 ∈ spanNat n) :
    IsCoprime a (n : ℤ) := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ha; exact ⟨1, -k, by linear_combination hk⟩
private lemma mennickeSymbol_spanNat_self {n : ℕ} {a : ℤ} (ha : a - 1 ∈ spanNat n) :
    RelativeSpecialK1.mennickeSymbol ℤ (spanNat n) ha (Ideal.mem_span_singleton_self (n : ℤ))
      (isCoprime_of_mem_spanNat ha) = 1 := by
  rw [RelativeSpecialK1.mennickeSymbol_congr_right (by simp : (1 : ℤ) - 1 ∈ spanNat n) ha
    (Ideal.mem_span_singleton_self (n : ℤ)) isCoprime_one_left (isCoprime_of_mem_spanNat ha)
    (Ideal.mem_span_singleton.mp ha)]
  exact RelativeSpecialK1.mennickeSymbol_one_right _
private def intChar (n : ℕ) (a c : ℤ) (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a c) :
    RelativeSpecialK1 ℤ (spanNat n) :=
  RelativeSpecialK1.mennickeSymbol ℤ (spanNat n) ha (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)
    ((isCoprime_of_mem_spanNat ha).mul_right hcop)
private lemma intChar_congr {n : ℕ} {a a' c c' : ℤ}
    (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a c) (ha' : a' - 1 ∈ spanNat n)
    (hcop' : IsCoprime a' c') (haa' : a = a') (hcc' : c = c') :
    intChar n a c ha hcop = intChar n a' c' ha' hcop' :=
  RelativeSpecialK1.mennickeSymbol_congr _ _ _ _ _ _ haa' (by rw [hcc'])
private lemma intChar_eq_mennickeSymbol {n : ℕ} {a b : ℤ}
    (ha : a - 1 ∈ spanNat n) (hb : b ∈ spanNat n) (hcop : IsCoprime a b) :
    intChar n a b ha hcop = RelativeSpecialK1.mennickeSymbol ℤ (spanNat n) ha hb hcop := by
  unfold intChar; rw [← RelativeSpecialK1.mennickeSymbol_mul_left ha
    (Ideal.mem_span_singleton_self (n : ℤ)) hb (isCoprime_of_mem_spanNat ha) hcop,
    mennickeSymbol_spanNat_self ha, one_mul]
private lemma intChar_one_right {n : ℕ} {a : ℤ} (ha : a - 1 ∈ spanNat n) :
    intChar n a 1 ha isCoprime_one_right = 1 := by
  unfold intChar; rw [RelativeSpecialK1.mennickeSymbol_congr _ _ _ ha
    (Ideal.mem_span_singleton_self (n : ℤ)) (isCoprime_of_mem_spanNat ha) rfl (mul_one (n : ℤ))]
  exact mennickeSymbol_spanNat_self ha
private lemma intChar_one_left {n : ℕ} (c : ℤ) :
    intChar n 1 c (by simp : (1 : ℤ) - 1 ∈ spanNat n) isCoprime_one_left = 1 :=
  RelativeSpecialK1.mennickeSymbol_eq_one_of_right_eq_one _ _ _ rfl
private lemma intChar_mul_right {n : ℕ} {a c₁ c₂ : ℤ} (ha : a - 1 ∈ spanNat n)
    (hcop₁ : IsCoprime a c₁) (hcop₂ : IsCoprime a c₂) :
    intChar n a (c₁ * c₂) ha (hcop₁.mul_right hcop₂) =
      intChar n a c₁ ha hcop₁ * intChar n a c₂ ha hcop₂ := by
  unfold intChar; rw [RelativeSpecialK1.mennickeSymbol_mul_left]
  have hmul := RelativeSpecialK1.mennickeSymbol_mul_left ha (Ideal.mem_span_singleton_self (n : ℤ))
    (Ideal.mem_span_singleton.mpr ⟨c₁ * c₂, rfl⟩) (isCoprime_of_mem_spanNat ha)
    ((isCoprime_of_mem_spanNat ha).mul_right (hcop₁.mul_right hcop₂))
  rw [mennickeSymbol_spanNat_self ha, one_mul] at hmul; rw [hmul]
  exact RelativeSpecialK1.mennickeSymbol_congr _ _ _ _ _ _ rfl (by ring)
private lemma intChar_pow_right {n : ℕ} {a c : ℤ} (ha : a - 1 ∈ spanNat n)
    (hcop : IsCoprime a c) (m : ℕ) :
    intChar n a (c ^ m) ha (hcop.pow_right : IsCoprime a (c ^ m)) =
      (intChar n a c ha hcop) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero (intChar n a c ha hcop)]
    exact (intChar_congr ha _ ha isCoprime_one_right rfl (pow_zero c)).trans (intChar_one_right ha)
  | succ m ih =>
    have hcop_m : IsCoprime a (c ^ m) := hcop.pow_right
    have hcongr : intChar n a (c ^ (m + 1)) ha (hcop.pow_right : IsCoprime a (c ^ (m + 1))) =
        intChar n a (c ^ m * c) ha (hcop_m.mul_right hcop) :=
      intChar_congr ha _ ha _ rfl (pow_succ c m)
    rw [hcongr, intChar_mul_right ha hcop_m hcop, ih, pow_succ]
private lemma intChar_congr_mod_right {n : ℕ} {a c c' : ℤ}
    (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a c) (hcop' : IsCoprime a c') (hdvd : a ∣ c' - c) :
    intChar n a c' ha hcop' = intChar n a c ha hcop := by
  obtain ⟨s, hs⟩ := hdvd
  have hc' : (n : ℤ) * c' = (n : ℤ) * c + ((n : ℤ) * s) * a := by linear_combination (n : ℤ) * hs
  have hns : (n : ℤ) * s ∈ spanNat n := Ideal.mem_span_singleton.mpr ⟨s, rfl⟩
  have hcop_nc : IsCoprime a ((n : ℤ) * c) := (isCoprime_of_mem_spanNat ha).mul_right hcop
  have hcop_shift : IsCoprime a ((n : ℤ) * c + ((n : ℤ) * s) * a) := by
    let ⟨u, v, huv⟩ := hcop_nc; exact ⟨u - v * ((n : ℤ) * s), v, by linear_combination huv⟩
  unfold intChar
  rw [RelativeSpecialK1.mennickeSymbol_congr ha _ _ ha
    ((spanNat n).add_mem (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩) ((spanNat n).mul_mem_right a hns))
    hcop_shift rfl hc']
  exact RelativeSpecialK1.mennickeSymbol_add_mul_left ha _ hcop_nc hns
private lemma isCoprime_neg_one_right_int (a : ℤ) : IsCoprime a (-1) := ⟨0, -1, by ring⟩
private lemma intChar_neg_one_right {n : ℕ} {a : ℤ} (ha : a - 1 ∈ spanNat n) :
    intChar n a (-1) ha (isCoprime_neg_one_right_int a) = 1 := by
  have hcop_a1 : IsCoprime a (a - 1) := ⟨1, -1, by ring⟩
  rw [intChar_congr_mod_right ha hcop_a1 (isCoprime_neg_one_right_int a) ⟨-1, by ring⟩,
    intChar_eq_mennickeSymbol ha ha hcop_a1,
    RelativeSpecialK1.mennickeSymbol_congr_right (by simp : (1 : ℤ) - 1 ∈ spanNat n) ha ha
      isCoprime_one_left hcop_a1 dvd_rfl,
    RelativeSpecialK1.mennickeSymbol_one_right]
private lemma intChar_pow_left {n : ℕ} {a c : ℤ} (ha : a - 1 ∈ spanNat n)
    (hcop : IsCoprime a c) (e : ℕ) :
    intChar n (a ^ e) c (pow_sub_one_mem_ideal ha e) (hcop.pow_left : IsCoprime (a ^ e) c) =
      (intChar n a c ha hcop) ^ e :=
  RelativeSpecialK1.mennickeSymbol_pow_right ha _ _ e
private lemma intChar_congr_mod_left {n : ℕ} {a a' c : ℤ}
    (ha : a - 1 ∈ spanNat n) (ha' : a' - 1 ∈ spanNat n)
    (hcop : IsCoprime a c) (hcop' : IsCoprime a' c) (hdvd : ((n : ℤ) * c) ∣ a' - a) :
    intChar n a' c ha' hcop' = intChar n a c ha hcop :=
  RelativeSpecialK1.mennickeSymbol_congr_right ha ha' _ _ _ hdvd
private lemma intChar_eq_one_of_dvd_sub_one {n : ℕ} {a c : ℤ}
    (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a c) (hdvd : ((n : ℤ) * c) ∣ a - 1) :
    intChar n a c ha hcop = 1 :=
  (intChar_congr_mod_left (by simp) ha isCoprime_one_left hcop hdvd).trans (intChar_one_left c)
private lemma eq_one_of_pow_eq_one_of_coprime {G : Type*} [Group G] {g : G} {m e : ℕ}
    (hm : g ^ m = 1) (he : g ^ e = 1) (hcop : Nat.Coprime m e) : g = 1 := by
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  rw [← _root_.zpow_one g, ← huv, _root_.zpow_add, mul_comm u, mul_comm v, _root_.zpow_mul,
    _root_.zpow_mul]; simp [_root_.zpow_natCast, hm, he]
private lemma nat_mul_prime_dvd_pow_sub_one {n p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a (p : ℤ)) :
    ((n : ℤ) * (p : ℤ)) ∣ a ^ (if p ∣ n then p else p - 1) - 1 := by
  have hna : (n : ℤ) ∣ a - 1 := Ideal.mem_span_singleton.mp ha
  split_ifs with hpn
  · rw [show a ^ p - 1 = (a - 1) * ∑ i ∈ Finset.range p, a ^ i by rw [mul_comm, geom_sum_mul]]
    refine mul_dvd_mul hna ?_
    have hpa1 : (p : ℤ) ∣ a - 1 := dvd_trans (Int.natCast_dvd_natCast.mpr hpn) hna
    have ha_mod : (a : ZMod p) = 1 := sub_eq_zero.mp <| by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpa1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simp [ha_mod])
  · have hn_pow : (n : ℤ) ∣ a ^ (p - 1) - 1 :=
      dvd_trans hna ⟨∑ i ∈ Finset.range (p - 1), a ^ i, by rw [mul_comm, geom_sum_mul]⟩
    exact (((hp.coprime_iff_not_dvd.mpr hpn).symm).isCoprime).mul_dvd hn_pow
      (Int.prime_dvd_pow_sub_one hp hcop)
private lemma intChar_eq_one_of_prime_gt {n p q : ℕ} (hp : p.Prime) (hpq : p < q) (hq : q.Prime)
    (hq4 : q % 4 = 3) {ε a : ℤ} (hε : ε = 1 ∨ ε = -1) (ha : a - 1 ∈ spanNat n)
    (hcop : IsCoprime a (p : ℤ)) (hdiff : ((n : ℤ) * (p : ℤ)) ∣ ε * (q : ℤ) - a)
    (hcop_me : Nat.Coprime ((q - 1) / 2) (if p ∣ n then p else p - 1)) :
    intChar n a (p : ℤ) ha hcop = 1 := by
  let e : ℕ := if p ∣ n then p else p - 1
  have hpowe : (intChar n a (p : ℤ) ha hcop) ^ e = 1 := (intChar_pow_left ha hcop e).symm.trans
    (intChar_eq_one_of_dvd_sub_one _ _ (nat_mul_prime_dvd_pow_sub_one hp ha hcop))
  let a' : ℤ := ε * (q : ℤ)
  have ha' : a' - 1 ∈ spanNat n := Ideal.mem_span_singleton.mpr
    (by simpa using dvd_add (dvd_trans ⟨(p : ℤ), rfl⟩ hdiff) (Ideal.mem_span_singleton.mp ha))
  have hcop' : IsCoprime a' (p : ℤ) := by
    have hqp : IsCoprime (q : ℤ) (p : ℤ) :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos hpq)).isCoprime
    rcases hε with rfl | rfl <;> [simpa [a'] using hqp; simpa [a'] using hqp.neg_left]
  let m : ℕ := (q - 1) / 2; have hqm : q - 1 = m * 2 := by omega
  have hcop_pq : IsCoprime (p : ℤ) (q : ℤ) :=
    ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos hpq)).symm).isCoprime
  have hdvd : (q : ℤ) ∣ ((p : ℤ) ^ m - 1) * ((p : ℤ) ^ m - (-1)) :=
    (show (p : ℤ) ^ (q - 1) - 1 = ((p : ℤ) ^ m - 1) * ((p : ℤ) ^ m - (-1)) by
      rw [hqm, pow_mul]; ring) ▸ Int.prime_dvd_pow_sub_one hq hcop_pq
  have ha'_dvd_q : a' ∣ (q : ℤ) := ⟨ε, by rcases hε with rfl | rfl <;> simp [a']⟩
  have hpowm : (intChar n a (p : ℤ) ha hcop) ^ m = 1 := by
    rw [← intChar_congr_mod_left ha ha' hcop hcop' hdiff, ← intChar_pow_right ha' hcop' m]
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdvd with h1 | hneg1
    · exact (intChar_congr_mod_right ha' isCoprime_one_right _ (dvd_trans ha'_dvd_q h1)).trans
        (intChar_one_right ha')
    · exact (intChar_congr_mod_right ha' (isCoprime_neg_one_right_int a') _
        (dvd_trans ha'_dvd_q hneg1)).trans (intChar_neg_one_right ha')
  exact eq_one_of_pow_eq_one_of_coprime hpowm hpowe hcop_me
private lemma exists_shift_mod_four_eq_three {n p : ℕ} (hp_odd : p % 2 = 1) {a : ℤ}
    (ha : a - 1 ∈ spanNat n) : ∃ k : ℤ, (-a + k * ((n : ℤ) * (p : ℤ))) % 4 = 3 := by
  have hna : (n : ℤ) ∣ a - 1 := Ideal.mem_span_singleton.mp ha
  let d : ℤ := (n : ℤ) * (p : ℤ)
  by_cases h2n : (2 : ℕ) ∣ n
  · by_cases h4n : (4 : ℕ) ∣ n
    · obtain ⟨t, ht⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h4n) hna; exact ⟨0, by omega⟩
    · obtain ⟨t, ht⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h2n) hna
      obtain ⟨m, rfl⟩ := h2n
      obtain ⟨r, hr⟩ := (Nat.odd_iff.mpr (by omega : m % 2 = 1)).mul (Nat.odd_iff.mpr hp_odd)
      have hr' : (m : ℤ) * (p : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
      have hd_eq : d = 4 * (r : ℤ) + 2 := by
        have hd_cast : d = 2 * ((m : ℤ) * (p : ℤ)) := by dsimp [d]; ring
        linear_combination hd_cast + 2 * hr'
      by_cases ha4 : (-a) % 4 = 3 <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩]
  · obtain ⟨r, hr⟩ := (Nat.odd_iff.mpr (by omega : n % 2 = 1)).mul (Nat.odd_iff.mpr hp_odd)
    have hd_eq : d = 2 * (r : ℤ) + 1 := by dsimp [d]; exact_mod_cast hr
    have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hr2 : (r : ℤ) % 2 = 0 ∨ (r : ℤ) % 2 = 1 := by omega
    rcases hr2 with hr0 | hr1 <;> rcases ha4 with h0 | h1 | h2 | h3 <;>
      first | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩ | exact ⟨3, by omega⟩
private lemma intChar_prime_two_eq_one {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a ((2 : ℕ) : ℤ)) :
    intChar n a ((2 : ℕ) : ℤ) ha hcop = 1 := by
  by_cases h2n : 2 ∣ n
  · have ha_odd : a % 2 = 1 := by
      obtain ⟨t, ht⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h2n)
        (Ideal.mem_span_singleton.mp ha); omega
    have hs_ex : ∃ (s ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ε * s = a ∧ s % 4 = 3 ∧
        IsCoprime s ((2 * n : ℕ) : ℤ) := by
      have hcop_aM : IsCoprime a ((2 * n : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; exact hcop.mul_right (isCoprime_of_mem_spanNat ha)
      by_cases ha4 : a % 4 = 3
      · exact ⟨a, 1, Or.inl rfl, one_mul a, ha4, hcop_aM⟩
      · exact ⟨-a, -1, Or.inr rfl, by ring, by omega, hcop_aM.neg_left⟩
    obtain ⟨s, ε, hε, hεs, hs4, hcop_s⟩ := hs_ex
    obtain ⟨q, hq2, hq, hq_zmod⟩ :=
      Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega : 2 * n ≠ 0) hcop_s
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hq_zmod.symm
    have hdiff : ((n : ℤ) * ((2 : ℕ) : ℤ)) ∣ ε * (q : ℤ) - a := ⟨ε * t, by
      have h2 : ((2 * n : ℕ) : ℤ) = (n : ℤ) * ((2 : ℕ) : ℤ) := by push_cast; ring
      linear_combination ε * ht + ε * t * h2 + hεs⟩
    have hq4 : q % 4 = 3 := by
      obtain ⟨n₀, rfl⟩ := h2n
      have hw : (q : ℤ) - s = 4 * ((n₀ : ℤ) * t) := by
        have hcast : ((2 * (2 * n₀) : ℕ) : ℤ) = 4 * (n₀ : ℤ) := by push_cast; ring
        linear_combination ht + t * hcast
      omega
    exact intChar_eq_one_of_prime_gt Nat.prime_two hq2 hq hq4 hε ha hcop hdiff
      (by rw [ite_eq_left_iff.mpr fun h ↦ absurd h2n h]
          exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  · have ha_odd : ((2 : ℕ) : ℤ) ∣ a - 1 := by
      have hnot2 : ¬ ((2 : ℤ) ∣ a) := fun ⟨k, hk⟩ ↦ by
        obtain ⟨u, v, huv⟩ := hcop
        have h1 : (2 : ℤ) ∣ 1 := ⟨u * k + v, by subst hk; linear_combination -huv⟩; omega
      change (2 : ℤ) ∣ a - 1; omega
    exact intChar_eq_one_of_dvd_sub_one ha hcop
      ((((Nat.prime_two.coprime_iff_not_dvd.mpr h2n).symm).isCoprime).mul_dvd
        (Ideal.mem_span_singleton.mp ha) ha_odd)
private lemma intChar_odd_prime_eq_one {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    {a : ℤ} (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a (p : ℤ)) :
    intChar n a (p : ℤ) ha hcop = 1 := by
  have hp_odd : p % 2 = 1 := Nat.Prime.mod_two_eq_one_iff_ne_two hp |>.mpr hp2
  let e : ℕ := if p ∣ n then p else p - 1
  have he_pos : 0 < e := by
    dsimp [e]; split_ifs <;> [exact hp.pos; exact Nat.sub_pos_of_lt hp.one_lt]
  obtain ⟨k₀, hk₀⟩ := exists_shift_mod_four_eq_three hp_odd ha
  let x₀ : ℤ := -a + k₀ * ((n : ℤ) * (p : ℤ)); let L : ℕ := 4 * n * p
  have hL_pos : 0 < L := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hp.pos
  have hcop_x₀_L : IsCoprime x₀ (L : ℤ) := by
    have hcop4 : IsCoprime x₀ (4 : ℤ) := by
      obtain ⟨t, ht⟩ : (4 : ℤ) ∣ x₀ + 1 := by dsimp [x₀]; omega
      exact ⟨-1, t, by linear_combination -ht⟩
    have hcop_np : IsCoprime x₀ ((n : ℤ) * (p : ℤ)) := by
      obtain ⟨u, v, huv⟩ := ((isCoprime_of_mem_spanNat ha).mul_right hcop).neg_left
      exact ⟨u, v - u * k₀, by dsimp [x₀]; linear_combination huv⟩
    rw [show (L : ℤ) = 4 * ((n : ℤ) * (p : ℤ)) by dsimp [L]; ring]
    exact hcop4.mul_right hcop_np
  let F : Finset ℕ := e.primeFactors.filter (fun ℓ ↦ ¬ ℓ ∣ L); let S : ℕ := ∏ ℓ ∈ F, ℓ
  have hS_pos : 0 < S :=
    Finset.prod_pos fun ℓ hℓ ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos
  have hLS : Nat.Coprime L S := Nat.Coprime.prod_right fun ℓ hℓ ↦ by
    have hmem := Finset.mem_filter.mp hℓ
    exact ((Nat.prime_of_mem_primeFactors hmem.1).coprime_iff_not_dvd.mpr hmem.2).symm
  obtain ⟨u, v, huv⟩ := hLS.isCoprime
  let z : ℤ := x₀ * (v * (S : ℤ)) - u * (L : ℤ)
  have hzL : (L : ℤ) ∣ z - x₀ := ⟨-(x₀ * u + u), by dsimp [z]; linear_combination x₀ * huv⟩
  have hzS : (S : ℤ) ∣ z - (-1) := ⟨x₀ * v + v, by dsimp [z]; linear_combination -huv⟩
  have hcop_z : IsCoprime z ((L * S : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; refine IsCoprime.mul_right ?_ ?_
    · obtain ⟨w₁, w₂, hw⟩ := hcop_x₀_L; obtain ⟨tL, htL⟩ := hzL
      exact ⟨w₁, w₂ - w₁ * tL, by linear_combination hw + w₁ * htL⟩
    · obtain ⟨tS, htS⟩ := hzS; exact ⟨-1, tS, by linear_combination -htS⟩
  obtain ⟨q, hqp, hq, hq_zmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq p (Nat.mul_ne_zero hL_pos.ne' hS_pos.ne') hcop_z
  have hLS_dvd : ((L : ℤ) * (S : ℤ)) ∣ (q : ℤ) - z := by
    simpa [Nat.cast_mul] using Int.modEq_iff_dvd.mp hq_zmod.symm
  have hqL : (L : ℤ) ∣ (q : ℤ) - x₀ := by
    simpa using dvd_add (dvd_trans ⟨(S : ℤ), rfl⟩ hLS_dvd) hzL
  have hqS : (S : ℤ) ∣ (q : ℤ) + 1 := by
    have hadd := dvd_add (dvd_trans ⟨(L : ℤ), mul_comm _ _⟩ hLS_dvd) hzS
    rwa [show (q : ℤ) - z + (z - -1) = (q : ℤ) + 1 by ring] at hadd
  have ha'_diff : ((n : ℤ) * (p : ℤ)) ∣ (-1 : ℤ) * (q : ℤ) - a := by
    obtain ⟨t, ht⟩ := hqL; dsimp [x₀] at ht
    have hL_cast : (L : ℤ) = 4 * ((n : ℤ) * (p : ℤ)) := by dsimp [L]; ring
    exact ⟨-4 * t - k₀, by linear_combination -ht - t * hL_cast⟩
  have hq4 : q % 4 = 3 := by
    obtain ⟨t, ht⟩ := hqL
    have hw : (q : ℤ) - x₀ = 4 * ((n : ℤ) * (p : ℤ) * t) := by
      have hcast : (L : ℤ) = 4 * (n : ℤ) * (p : ℤ) := by dsimp [L]
      linear_combination ht + t * hcast
    have hx₀4 : x₀ % 4 = 3 := hk₀; omega
  refine intChar_eq_one_of_prime_gt hp hqp hq hq4 (Or.inr rfl) ha hcop ha'_diff ?_
  by_contra hnot; obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hnot
  have hℓm : ℓ ∣ (q - 1) / 2 := dvd_trans hℓ_dvd (Nat.gcd_dvd_left _ e)
  have hℓe : ℓ ∣ e := dvd_trans hℓ_dvd (Nat.gcd_dvd_right _ e)
  have hℓ_gt2 : 2 < ℓ := lt_of_le_of_ne hℓ_prime.two_le (by rintro rfl; omega)
  have hℓ_q_sub : (ℓ : ℤ) ∣ (q : ℤ) - 1 := by
    have hqm : q - 1 = 2 * ((q - 1) / 2) := by omega
    have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    exact hcast ▸ Int.natCast_dvd_natCast.mpr (hqm ▸ dvd_mul_of_dvd_right hℓm 2)
  have hℓ_q_add : (ℓ : ℤ) ∣ (q : ℤ) + 1 := by
    by_cases hℓL : ℓ ∣ L
    · have hℓ_np : ℓ ∣ n * p := by
        rw [show L = 4 * (n * p) by dsimp [L]; ring] at hℓL
        rcases hℓ_prime.dvd_mul.mp hℓL with hℓ4 | hnp
        · exfalso; have := Nat.le_of_dvd (by decide)
            (hℓ_prime.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using hℓ4)); omega
        · exact hnp
      have hℓn : ℓ ∣ n := by
        rcases hℓ_prime.dvd_mul.mp hℓ_np with hln | hlp
        · exact hln
        · have hℓp_eq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ_prime hp).mp hlp
          subst hℓp_eq
          by_cases hpn : ℓ ∣ n
          · exact hpn
          · exfalso
            have := Nat.le_of_dvd (by omega) (show ℓ ∣ ℓ - 1 by simpa [e, hpn] using hℓe); omega
      have hna' : (n : ℤ) ∣ (-1 : ℤ) * (q : ℤ) - 1 := by
        simpa using dvd_add (dvd_trans ⟨(p : ℤ), rfl⟩ ha'_diff)
          (Ideal.mem_span_singleton.mp ha)
      have hℓ_a' : (ℓ : ℤ) ∣ (-1 : ℤ) * (q : ℤ) - 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hℓn) hna'
      exact (show -((-1 : ℤ) * (q : ℤ) - 1) = (q : ℤ) + 1 by ring) ▸ dvd_neg.mpr hℓ_a'
    · have hmemF : ℓ ∈ F :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ_prime, hℓe, he_pos.ne'⟩, hℓL⟩
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hmemF)) hqS
  have hle2 : ℓ ≤ 2 := Nat.le_of_dvd (by decide)
    (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hℓ_q_add hℓ_q_sub))
  omega
private lemma intChar_nat_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ), m ≠ 0 → ∀ {a : ℤ} (ha : a - 1 ∈ spanNat n) (hcop : IsCoprime a (m : ℤ)),
      intChar n a (m : ℤ) ha hcop = 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm0 a ha hcop
    by_cases hm1 : m = 1
    · subst hm1; exact (intChar_congr ha hcop ha isCoprime_one_right rfl Int.cast_one).trans
        (intChar_one_right ha)
    · let p : ℕ := m.minFac; have hp : p.Prime := Nat.minFac_prime hm1
      let k : ℕ := m / p; have hpk : p * k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hk0 : k ≠ 0 := fun hk ↦ by rw [hk, mul_zero] at hpk; exact hm0 hpk.symm
      have hkm : k < m := Nat.div_lt_self (by omega) hp.one_lt
      have hcop_pk : IsCoprime a ((p : ℤ) * (k : ℤ)) := by simpa [← Nat.cast_mul, hpk] using hcop
      have hcop_p : IsCoprime a (p : ℤ) := hcop_pk.of_mul_right_left
      have hcop_k : IsCoprime a (k : ℤ) := hcop_pk.of_mul_right_right
      have hchar_p : intChar n a (p : ℤ) ha hcop_p = 1 := by
        by_cases hp2 : p = 2
        · have hcop2 : IsCoprime a ((2 : ℕ) : ℤ) := by simpa [hp2] using hcop_p
          exact (intChar_congr ha hcop_p ha hcop2 rfl (by simp [hp2])).trans
            (intChar_prime_two_eq_one hn ha hcop2)
        · exact intChar_odd_prime_eq_one hn hp hp2 ha hcop_p
      rw [intChar_congr ha hcop ha (hcop_p.mul_right hcop_k) rfl (by rw [← Nat.cast_mul, hpk]),
        intChar_mul_right ha hcop_p hcop_k, hchar_p, ih k hkm hk0 ha hcop_k, one_mul]

/-- **Mennicke's vanishing theorem for symbols over `ℤ`**: for every ideal `I : Ideal ℤ` and every
coprime pair `(a, b)` with `a - 1 ∈ I` and `b ∈ I`, `mennickeSymbol ℤ I ha hb hcop = 1`. -/
theorem RelativeSpecialK1.mennickeSymbol_int_eq_one (I : Ideal ℤ) {a b : ℤ}
    (ha : a - 1 ∈ I) (hb : b ∈ I) (hcop : IsCoprime a b) :
    RelativeSpecialK1.mennickeSymbol ℤ I ha hb hcop = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, I = spanNat n := by
    obtain ⟨g, rfl⟩ : ∃ g : ℤ, I = Ideal.span {g} :=
      ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
    refine ⟨g.natAbs, ?_⟩
    rcases Int.natAbs_eq g with hg | hg
    · conv_lhs => rw [hg]
    · conv_lhs => rw [hg]; exact Ideal.span_singleton_neg _
  by_cases hn0 : n = 0
  · subst hn0
    have : Subsingleton (RelativeSpecialK1 ℤ (spanNat 0)) :=
      (by simp [spanNat] : spanNat 0 = ⊥) ▸ inferInstance
    exact Subsingleton.elim _ _
  · by_cases hn1 : n = 1
    · subst hn1
      have : Subsingleton (RelativeSpecialK1 ℤ (spanNat 1)) :=
        (by simp [spanNat] : spanNat 1 = ⊤) ▸
          (PaperLib.Algebra.KTheory.RelativeSpecialK1.topEquiv ℤ).injective.subsingleton
      exact Subsingleton.elim _ _
    · have hn2 : 2 ≤ n := by omega
      by_cases hb0 : b = 0
      · exact RelativeSpecialK1.mennickeSymbol_eq_one_of_left_eq_zero ha hb hcop hb0
      · rw [← intChar_eq_mennickeSymbol ha hb hcop]
        have hm0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
        rcases Int.natAbs_eq b with hb_pos | hb_neg
        · have hcop_abs : IsCoprime a (b.natAbs : ℤ) := hb_pos ▸ hcop
          rw [intChar_congr ha hcop ha hcop_abs rfl hb_pos]
          exact intChar_nat_eq_one hn2 b.natAbs hm0 ha hcop_abs
        · have hb_eq : b = (-1) * (b.natAbs : ℤ) := by linarith
          have hcop_abs : IsCoprime a (b.natAbs : ℤ) := by
            obtain ⟨u, v, huv⟩ := hcop; exact ⟨u, -v, by linear_combination huv - v * hb_eq⟩
          have hcop_neg1 : IsCoprime a (-1 : ℤ) := isCoprime_neg_one_right_int a
          rw [intChar_congr ha hcop ha (hcop_neg1.mul_right hcop_abs) rfl hb_eq,
            intChar_mul_right ha hcop_neg1 hcop_abs, intChar_neg_one_right ha,
            intChar_nat_eq_one hn2 b.natAbs hm0 ha hcop_abs, one_mul]
/-- **Mennicke's theorem**: for every ideal `I : Ideal ℤ`, the relative special Whitehead group
`SK₁(ℤ, I)` is trivial. -/
instance instSubsingletonRelativeSpecialK1Int (I : Ideal ℤ) :
    Subsingleton (RelativeSpecialK1 ℤ I) := by
  have : Ring.HasStableRange 2 ℤ := Ring.hasStableRange_two_int
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  obtain ⟨a, b, ha, hb, hcop, rfl⟩ :=
    RelativeSpecialK1.mennickeSymbol_surjective_of_hasStableRange_two I x
  exact RelativeSpecialK1.mennickeSymbol_int_eq_one I ha hb hcop
/-- Named theorem form of `instSubsingletonRelativeSpecialK1Int`: `SK₁(ℤ, I)` is trivial for every
ideal `I : Ideal ℤ`. -/
theorem RelativeSpecialK1.subsingleton_int (I : Ideal ℤ) :
    Subsingleton (RelativeSpecialK1 ℤ I) := inferInstance
/-- For every natural number `n : ℕ` (including `n = 0`), the canonical homomorphism
`K₂(ℤ) →* K₂(ZMod n)` is surjective. -/
theorem AlgebraicK2.map_intCast_zmod_surjective (n : ℕ) :
    Function.Surjective (AlgebraicK2.map (Int.castRingHom (ZMod n))) := by
  intro y; let I : Ideal ℤ := Ideal.span {(n : ℤ)}
  let e : (ℤ ⧸ I) ≃+* ZMod n := Int.quotientSpanNatEquivZMod n
  let x : AlgebraicK2 (ℤ ⧸ I) := AlgebraicK2.map e.symm.toRingHom y
  obtain ⟨z, hz⟩ := (PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_map_connectingHom ℤ I x).mp
    (Subsingleton.elim _ _)
  refine ⟨z, ?_⟩
  rw [show Int.castRingHom (ZMod n) = e.toRingHom.comp (Ideal.Quotient.mk I) from
    RingHom.ext_int _ _, AlgebraicK2.map_comp, MonoidHom.comp_apply, hz]
  dsimp only [x]; rw [AlgebraicK2.map_map, RingEquiv.toRingHom_comp_symm_toRingHom,
    AlgebraicK2.map_id, MonoidHom.id_apply]
/-- If `(R ⧸ I) ≃+* ZMod n` for some `n : ℕ`, then `K₂(R) →* K₂(R ⧸ I)` is surjective. -/
theorem AlgebraicK2.map_quotientMk_surjective_of_quotientEquivZMod {R : Type*} [CommRing R]
    (I : Ideal R) {n : ℕ} (e : (R ⧸ I) ≃+* ZMod n) :
    Function.Surjective (AlgebraicK2.map (Ideal.Quotient.mk I)) := by
  intro x
  obtain ⟨z, hz⟩ := AlgebraicK2.map_intCast_zmod_surjective n (AlgebraicK2.map e.toRingHom x)
  refine ⟨AlgebraicK2.map (Int.castRingHom R) z, ?_⟩
  have hhom : (Ideal.Quotient.mk I).comp (Int.castRingHom R) =
      e.symm.toRingHom.comp (Int.castRingHom (ZMod n)) := RingHom.ext_int _ _
  rw [AlgebraicK2.map_map, hhom, ← AlgebraicK2.map_map, hz, AlgebraicK2.map_map,
    RingEquiv.symm_toRingHom_comp_toRingHom, AlgebraicK2.map_id, MonoidHom.id_apply]

namespace RelativeSpecialK1
section ZModQuotient
variable {R : Type*} [CommRing R]
/-- If `(R ⧸ I) ≃+* ZMod n`, the connecting homomorphism `∂ : K₂(R/I) →* SK₁(R, I)` is trivial. -/
theorem connectingHom_eq_one_of_quotientEquivZMod (I : Ideal R) {n : ℕ}
    (e : (R ⧸ I) ≃+* ZMod n) (x : AlgebraicK2 (R ⧸ I)) :
    PaperLib.Algebra.KTheory.RelativeSpecialK1.connectingHom R I x = 1 :=
  (PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_map_connectingHom R I x).mpr
    (AlgebraicK2.map_quotientMk_surjective_of_quotientEquivZMod I e x)
/-- **Relative-to-absolute `SK₁` isomorphism criterion**: for any commutative ring `R`, ideal
`I : Ideal R`, and natural number `n : ℕ` (`n ≥ 0`), if `(R ⧸ I) ≃+* ZMod n`, then the canonical
homomorphism `PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1 R I : SK₁(R, I) →* SK₁(R)`
is bijective. -/
theorem toSpecialK1_bijective_of_quotientEquivZMod (I : Ideal R) {n : ℕ}
    (e : (R ⧸ I) ≃+* ZMod n) :
    Function.Bijective (PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1 R I) := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro y hy; rw [MonoidHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ :=
      (PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_connectingHom_toSpecialK1 R I y).mp hy
    exact connectingHom_eq_one_of_quotientEquivZMod I e x
  · intro z
    have : Subsingleton (SpecialK1 (R ⧸ I)) :=
      (PaperLib.Algebra.KTheory.SpecialK1.mapEquiv e).injective.subsingleton
    exact (PaperLib.Algebra.KTheory.RelativeSpecialK1.exact_toSpecialK1_map R I z).mp
      (Subsingleton.elim _ _)
/-- Bundled multiplicative isomorphism `SK₁(R, I) ≃* SK₁(R)` induced by `toSpecialK1 R I` whenever
`(R ⧸ I) ≃+* ZMod n` for some `n : ℕ`. -/
def equivSpecialK1OfQuotientZMod (I : Ideal R) {n : ℕ} (e : (R ⧸ I) ≃+* ZMod n) :
    RelativeSpecialK1 R I ≃* SpecialK1 R :=
  MulEquiv.ofBijective (PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1 R I)
    (toSpecialK1_bijective_of_quotientEquivZMod I e)
@[simp, grind =] theorem equivSpecialK1OfQuotientZMod_apply (I : Ideal R) {n : ℕ}
    (e : (R ⧸ I) ≃+* ZMod n) (x : RelativeSpecialK1 R I) :
    equivSpecialK1OfQuotientZMod I e x =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1 R I x := by rfl
theorem equivSpecialK1OfQuotientZMod_mkSL (I : Ideal R) {n : ℕ}
    (e : (R ⧸ I) ≃+* ZMod n) (m : ℕ) (A : relativeSL m R I) :
    equivSpecialK1OfQuotientZMod I e
        (PaperLib.Algebra.KTheory.RelativeSpecialK1.mkSL m A) =
      PaperLib.Algebra.KTheory.SpecialK1.mkSL m A.1 := by
  rw [equivSpecialK1OfQuotientZMod_apply,
    PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1_mkSL]
/-- Variant of `toSpecialK1_bijective_of_quotientEquivZMod` phrased via
`(R ⧸ I) ≃+* (ℤ ⧸ Ideal.span {(n : ℤ)})`. -/
theorem toSpecialK1_bijective_of_quotientEquivIntQuotientSpan (I : Ideal R) {n : ℕ}
    (e : (R ⧸ I) ≃+* (ℤ ⧸ Ideal.span {(n : ℤ)})) :
    Function.Bijective (PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1 R I) :=
  toSpecialK1_bijective_of_quotientEquivZMod I (e.trans (Int.quotientSpanNatEquivZMod n))
/-- Bundled multiplicative isomorphism `SK₁(R, I) ≃* SK₁(R)` whenever
`(R ⧸ I) ≃+* (ℤ ⧸ Ideal.span {(n : ℤ)})`. -/
def equivSpecialK1OfQuotientIntQuotientSpan (I : Ideal R) {n : ℕ}
    (e : (R ⧸ I) ≃+* (ℤ ⧸ Ideal.span {(n : ℤ)})) :
    RelativeSpecialK1 R I ≃* SpecialK1 R :=
  equivSpecialK1OfQuotientZMod I (e.trans (Int.quotientSpanNatEquivZMod n))
@[simp, grind =] theorem equivSpecialK1OfQuotientIntQuotientSpan_apply (I : Ideal R) {n : ℕ}
    (e : (R ⧸ I) ≃+* (ℤ ⧸ Ideal.span {(n : ℤ)})) (x : RelativeSpecialK1 R I) :
    equivSpecialK1OfQuotientIntQuotientSpan I e x =
      PaperLib.Algebra.KTheory.RelativeSpecialK1.toSpecialK1 R I x := by rfl
end ZModQuotient
end RelativeSpecialK1
end MennickeInt
end TauCeti
end
