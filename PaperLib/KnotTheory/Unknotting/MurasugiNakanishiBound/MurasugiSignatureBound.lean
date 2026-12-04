module

public import PaperLib.KnotTheory.TristramLevine.ClosedBraid.Basic
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import PaperLib.KnotTheory.Unknotting.MurasugiNakanishiBound.GordianCrossingDistance

import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.HermitianSignature.Basic
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Basic
import TauCeti.KnotTheory.Markov.Basic
import TauCeti.KnotTheory.SeifertMatrix.SEquivalence
import TauCeti.KnotTheory.TristramLevine.Basic
import TauCeti.KnotTheory.TristramLevine.SEquivalence
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# Murasugi--Tristram Signature and Nullity Crossing-Change Lower Bounds

Proves Cauchy eigenvalue interlacing and rank-1 Hermitian perturbation bounds (`|Δσ_ω| ≤ 2` and
`|Δ(|σ_ω| + η_ω)| ≤ 2`) for Seifert and closed-braid crossing changes, evenness of `|σ_ω| + η_ω`
on knots, and the Murasugi--Tristram signature--nullity unknotting lower bounds on the canonical
`IntegralSquareMatrix.IsKnotSeifertMatrix` and `PaperLib.MarkovQuotient` carriers under standard
Lean axioms.

## Main results (in `PaperLib.KnotTheory.ConcordanceUnknotLegend`)

- `abs_tristramLevineSignature_sub_le_of_codimOne_submatrix` and
  `abs_signature_add_nullity_sub_le_two_of_rank_le_one`: Cauchy interlacing and rank-`≤ 1`
  Hermitian perturbation bounds.
- `crossingChange_signatureJump_leTwo`: crossing-change jump bounds `|Δσ_ω| ≤ 2` and
  `|Δ(|σ_ω| + η_ω)| ≤ 2`.
- `half_natAbs_signature_le_seifertUnknottingNumber`,
  `half_natAbs_signature_add_nullity_le_seifertUnknottingNumber`,
  `half_natAbs_signature_le_braidUnknottingNumber`, and
  `murasugiBound_halfAbsSignature_leUnknotting`: Murasugi and Tristram--Levine lower bounds on
  unknotting numbers.

## References

- K. Murasugi, *On a certain numerical invariant of link types*, Trans. Amer. Math. Soc. **117**
  (1965), 387–422.
- A. G. Tristram, *Some cobordism invariants for links*, Proc. Cambridge Philos. Soc. **66**
  (1969), 251–264.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer, 1997, Chapter 6.
-/

public section

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open Matrix TauCeti TauCeti.KnotTheory PaperLib
open IntegralSquareMatrix (SEquivalent)
open PaperLib.MarkovBraid (toMarkovQuotient)

/-! ### 1. Crossing-Change Signature Jump Bound (`|Δσ_ω| ≤ 2` and `|Δ(|σ_ω| + η_ω)| ≤ 2`) -/

private lemma sig_congr {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) : hA.signature = hB.signature := by
  subst h; rfl

private lemma abs_sig_add_null_eq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) : |hA.signature| + (A.nullity : ℤ) = (Fintype.card ι : ℤ) - 2 * min
      (hA.posInertia : ℤ) hA.negInertia := by
  have := hA.posInertia_add_negInertia_add_nullity; rw [hA.signature_eq_posInertia_sub_negInertia]
  rcases le_total (hA.posInertia : ℤ) hA.negInertia with h | h <;> [rw [min_eq_left h,
    abs_of_nonpos (by omega)]; rw [min_eq_right h, abs_of_nonneg (by omega)]] <;> omega

private lemma codimOne_sig_add_null_step {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι ι ℝ) (f : κ ↪ ι) (hc : Fintype.card ι = Fintype.card κ + 1) (ω : ℂ) :
    |(|tristramLevineSignature V ω| + (tristramLevineNullity V ω : ℤ)) -
      (|tristramLevineSignature (V.submatrix f f) ω| + (tristramLevineNullity (V.submatrix f f) ω
        : ℤ))| ≤ 1 := by
  have hA := isHermitian_tristramLevineForm V ω; have := hA.posInertia_submatrix_le f
  have := hA.negInertia_submatrix_le f; have hp2 := hA.posInertia_le_submatrix_add_card_sub f
  have hn2 := hA.negInertia_le_submatrix_add_card_sub f; rw [hc] at hp2 hn2
  have hsig := sig_congr (hA.submatrix f) (isHermitian_tristramLevineForm (V.submatrix f f) ω)
    (tristramLevineForm_submatrix f V ω).symm
  have hnull := congrArg Matrix.nullity (tristramLevineForm_submatrix f V ω).symm
  simp only [tristramLevineSignature_def, tristramLevineNullity_def, ← hsig, ← hnull]
  rw [abs_sig_add_null_eq hA, abs_sig_add_null_eq (hA.submatrix f), hc, abs_le]; omega

/-- **Cauchy interlacing bound**: shared codim-`1` submatrix bounds `|Δσ_ω|` and `|Δ(|σ|+η)|`. -/
theorem abs_tristramLevineSignature_sub_le_of_codimOne_submatrix {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] (V₁ : Matrix ι₁ ι₁ ℝ) (V₂ : Matrix ι₂ ι₂ ℝ)
    (f₁ : κ ↪ ι₁) (f₂ : κ ↪ ι₂) (hc₁ : Fintype.card ι₁ = Fintype.card κ + 1)
    (hc₂ : Fintype.card ι₂ = Fintype.card κ + 1) (hsub : V₁.submatrix f₁ f₁ = V₂.submatrix f₂ f₂)
    (ω : ℂ) : |tristramLevineSignature V₁ ω - tristramLevineSignature V₂ ω| ≤ 2 ∧
      |(|tristramLevineSignature V₁ ω| + (tristramLevineNullity V₁ ω : ℤ)) -
        (|tristramLevineSignature V₂ ω| + (tristramLevineNullity V₂ ω : ℤ))| ≤ 2 := by
  have h1 := abs_tristramLevineSignature_sub_submatrix_le V₁ f₁ ω; rw [hc₁, hsub, abs_le] at h1
  have h2 := abs_tristramLevineSignature_sub_submatrix_le V₂ f₂ ω; rw [hc₂, abs_le] at h2
  have h1' := codimOne_sig_add_null_step V₁ f₁ hc₁ ω; rw [hsub, abs_le] at h1'
  have h2' := codimOne_sig_add_null_step V₂ f₂ hc₂ ω; rw [abs_le] at h2'
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- **Rank-`≤ 1` perturbation**: Hermitian `E` (`rank E ≤ 1`) shifts `σ`, `|σ|+η` by `≤ 2`. -/
theorem abs_signature_add_nullity_sub_le_two_of_rank_le_one {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] {A E : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hE : E.IsHermitian)
    (hrk : E.rank ≤ 1) : |(hA.add hE).signature - hA.signature| ≤ 2 ∧
      |(|(hA.add hE).signature| + ((A + E).nullity : ℤ)) - (|hA.signature| + (A.nullity : ℤ))| ≤
        2 := by
  refine ⟨by have := hA.abs_signature_add_sub_le_two_mul_rank hE; omega, ?_⟩
  suffices key : ∀ {B F : Matrix ι ι 𝕜} (hB : B.IsHermitian) (hF : F.IsHermitian), hF.negInertia = 0
      → F.rank ≤ 1 → |(|(hB.add hF).signature| + ((B + F).nullity : ℤ)) - (|hB.signature| +
        (B.nullity : ℤ))| ≤ 2 by
    have := hE.posInertia_add_negInertia_eq_rank
    rcases Nat.eq_zero_or_pos hE.negInertia with h0 | _; · exact key hA hE h0 hrk
    have h := key hA.neg hE.neg (by rw [hE.negInertia_neg]; omega) (by simpa using hrk)
    rwa [sig_congr (hA.neg.add hE.neg) (hA.add hE).neg (neg_add A E).symm, (hA.add
      hE).signature_neg, show -A + -E = -(A + E) from (neg_add A E).symm, nullity_neg,
      hA.signature_neg, nullity_neg, abs_neg, abs_neg] at h
  intro B F hB hF hFneg hFrk; rw [abs_sig_add_null_eq (hB.add hF), abs_sig_add_null_eq hB]
  have := hB.le_posInertia_add_of_negInertia_eq_zero hF hFneg
  have := hB.posInertia_add_le_add_rank_of_negInertia_eq_zero hF hFneg
  have := hB.negInertia_add_le_of_negInertia_eq_zero hF hFneg
  have hn2 : hB.negInertia ≤ (hB.add hF).negInertia + 1 := by
    have h := (hB.add hF).negInertia_add_le hF.neg; have := hF.posInertia_add_negInertia_eq_rank
    have hb : ∀ {M : Matrix ι ι 𝕜} (hM : M.IsHermitian), M = B → hM.negInertia = hB.negInertia :=
      by rintro _ _ rfl; rfl
    rw [hb _ (add_neg_cancel_right B F), hF.negInertia_neg] at h; omega
  rw [abs_le]; exact ⟨by omega, by omega⟩

private lemma map_add_smul_vecMulVec {m : ℕ} (V : Matrix (Fin m) (Fin m) ℤ) (u : Fin m → ℤ)
    (ε : ℤ) : (V + ε • vecMulVec u u).map ((↑) : ℤ → ℝ) = V.map ((↑) : ℤ → ℝ) +
      (ε : ℝ) • vecMulVec (fun i ↦ (u i : ℝ)) (fun i ↦ (u i : ℝ)) := by
  ext; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Int.cast_add, Int.cast_mul]

/-- Adding `ε • vecMulVec u u` changes `σ_ω` and `|σ_ω| + η_ω` by at most `2` at every `ω : ℂ`. -/
theorem abs_tristramLevineSignature_sub_le_of_vecMulVec {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℝ) (u : ι → ℝ) (ε : ℝ) (ω : ℂ) :
    |tristramLevineSignature (V + ε • vecMulVec u u) ω - tristramLevineSignature V ω| ≤ 2 ∧
      |(|tristramLevineSignature (V + ε • vecMulVec u u) ω| +
          (tristramLevineNullity (V + ε • vecMulVec u u) ω : ℤ)) -
        (|tristramLevineSignature V ω| + (tristramLevineNullity V ω : ℤ))| ≤ 2 := by
  let A := tristramLevineForm V ω; have hA := isHermitian_tristramLevineForm V ω
  let E := vecMulVec (fun i ↦ ((2 * (1 - ω.re) * ε : ℝ) : ℂ) * (u i : ℂ)) (fun i ↦ (u i : ℂ))
  have hE : E.IsHermitian := by ext; simp [E, conjTranspose_apply, vecMulVec_apply]; ring
  have hAE : tristramLevineForm (V + ε • vecMulVec u u) ω = A + E := by
    ext; simp only [tristramLevineForm_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, A, E]; push_cast
    rw [show (2 * (1 - (ω.re : ℂ))) = 1 - ω + (1 - starRingEnd ℂ ω) from
      Complex.ext (by simp; ring) (by simp)]; ring
  rw [tristramLevineSignature_def, sig_congr _ (hA.add hE) hAE, tristramLevineNullity_def, hAE,
    tristramLevineSignature_def V ω, tristramLevineNullity_def V ω]
  exact abs_signature_add_nullity_sub_le_two_of_rank_le_one hA hE (rank_vecMulVec_le _ _)

/-- A Seifert crossing change `X ~ Y` changes `tristramLevineSignature` by at most `2`. -/
theorem IsSeifertCrossingChange.abs_signature_sub_le {X Y : IntegralSquareMatrix}
    (h : IsSeifertCrossingChange X Y) (ω : ℂ) : |tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ))
      ω - tristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) ω| ≤ 2 := by
  rcases (isSeifertCrossingChange_iff X Y).mp h with
    ⟨_, _, m, V₁, _, u, ε, _, hXV₁, hYV₂, rfl⟩
  rw [hXV₁.tristramLevineSignature_eq ω, hYV₂.tristramLevineSignature_eq ω,
    map_add_smul_vecMulVec, abs_sub_comm]
  exact (abs_tristramLevineSignature_sub_le_of_vecMulVec _ _ _ ω).1

/-- A Seifert crossing change `X ~ Y` changes `|σ_ω| + η_ω` by at most `2` at `ω ≠ 1`. -/
theorem IsSeifertCrossingChange.abs_signature_add_nullity_sub_le {X Y : IntegralSquareMatrix}
    (h : IsSeifertCrossingChange X Y) {ω : Circle} (hω : ω ≠ 1) :
    |(|tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω| + (tristramLevineNullity (X.2.map ((↑)
      : ℤ → ℝ)) ω : ℤ)) - (|tristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) ω| +
      (tristramLevineNullity (Y.2.map ((↑) : ℤ → ℝ)) ω : ℤ))| ≤ 2 := by
  rcases (isSeifertCrossingChange_iff X Y).mp h with
    ⟨_, _, m, V₁, _, u, ε, _, hXV₁, hYV₂, rfl⟩
  have hωc : (ω : ℂ) ≠ 1 := fun hc ↦ hω (Circle.ext hc)
  rw [hXV₁.tristramLevineSignature_eq ω, hYV₂.tristramLevineSignature_eq ω,
    hXV₁.tristramLevineNullity_eq hωc, hYV₂.tristramLevineNullity_eq hωc, map_add_smul_vecMulVec,
    abs_sub_comm]; exact (abs_tristramLevineSignature_sub_le_of_vecMulVec _ _ _ ω).2

/-- A closed-braid crossing change changes `MarkovQuotient.tristramLevineSignature` by `≤ 2`. -/
theorem IsBraidCrossingChange.abs_signature_sub_le {x y : MarkovQuotient}
    (h : IsBraidCrossingChange x y) (ω : ℂ) :
    |MarkovQuotient.tristramLevineSignature x ω -
      MarkovQuotient.tristramLevineSignature y ω| ≤ 2 := by
  rcases (isBraidCrossingChange_iff x y).mp h with ⟨n, u, v, i, ε, rfl, rfl⟩
  rw [MarkovQuotient.tristramLevineSignature_toMarkovQuotient,
    MarkovQuotient.tristramLevineSignature_toMarkovQuotient,
    MarkovBraid.tristramLevineSignature_mk, MarkovBraid.tristramLevineSignature_mk]
  obtain ⟨m, e₁, e₂, vec, heq⟩ := exists_seifertMatrixFin_flipLetter_eq_add_vecMulVec u v i ε
  have h1 := (tristramLevineSignature_submatrix_equiv_self e₁.symm
    ((u ++ (i, ε) :: v).seifertMatrix.map ((↑) : ℤ → ℝ)) ω).symm
  have h2 := (tristramLevineSignature_submatrix_equiv_self e₂.symm
    ((u ++ (i, -ε) :: v).seifertMatrix.map ((↑) : ℤ → ℝ)) ω).symm
  rw [submatrix_map, Equiv.symm_symm] at h1 h2; rw [h1, h2, heq, map_add_smul_vecMulVec,
    abs_sub_comm]; exact (abs_tristramLevineSignature_sub_le_of_vecMulVec _ _ _ ω).1

/-- **Crossing-change signature jump bound** (`|Δσ_ω| ≤ 2` and `|Δ(|σ_ω| + η_ω)| ≤ 2`). -/
theorem crossingChange_signatureJump_leTwo :
    (∀ {X Y : IntegralSquareMatrix} (ω : ℂ), IsSeifertCrossingChange X Y → |tristramLevineSignature
        (X.2.map ((↑) : ℤ → ℝ)) ω - tristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) ω| ≤ 2) ∧
    (∀ {X Y : IntegralSquareMatrix} {ω : Circle}, ω ≠ 1 → IsSeifertCrossingChange X Y →
        |(|tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω| + (tristramLevineNullity (X.2.map
          ((↑) : ℤ → ℝ)) ω : ℤ)) - (|tristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) ω| +
          (tristramLevineNullity (Y.2.map ((↑) : ℤ → ℝ)) ω : ℤ))| ≤ 2) ∧
    (∀ {x y : MarkovQuotient} (ω : ℂ), IsBraidCrossingChange x y →
        |MarkovQuotient.tristramLevineSignature x ω -
          MarkovQuotient.tristramLevineSignature y ω| ≤ 2) :=
  ⟨fun ω h ↦ h.abs_signature_sub_le ω, fun hω h ↦ h.abs_signature_add_nullity_sub_le hω, fun ω h ↦
    h.abs_signature_sub_le ω⟩

/-! ### 2. Murasugi--Tristram Signature--Nullity Lower Bounds -/

private lemma even_abs_sig_add_null_of_even_card {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ)
    (heven : Even (Fintype.card ι)) (ω : ℂ) : Even (|tristramLevineSignature
      (V.map ((↑) : ℤ → ℝ)) ω| + (tristramLevineNullity (V.map ((↑) : ℤ → ℝ)) ω : ℤ)) := by
  obtain ⟨k, hk⟩ := heven; obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp
    (tristramLevineSignature_add_nullity_modEq_two (V.map ((↑) : ℤ → ℝ)) ω)
  rcases le_total 0 (tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω) with h0 | h0
  · rw [abs_of_nonneg h0]; exact ⟨(k : ℤ) - m, by omega⟩
  · rw [abs_of_nonpos h0]
    exact ⟨(k : ℤ) - m - tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω, by omega⟩

/-- For any integral knot Seifert matrix `X`, `|σ_ω(X)| + η_ω(X)` is even at every `ω : ℂ`. -/
theorem even_abs_signature_add_nullity_of_isKnotSeifertMatrix {X : IntegralSquareMatrix}
    (hX : X.IsKnotSeifertMatrix) (ω : ℂ) : Even (|tristramLevineSignature
      (X.2.map ((↑) : ℤ → ℝ)) ω| + (tristramLevineNullity (X.2.map ((↑) : ℤ → ℝ)) ω : ℤ)) := by
  have hV := IntegralSquareMatrix.isKnotSeifertMatrix_iff.mp hX
  obtain ⟨g, e', _, _⟩ := hV.exists_congr_seifertIntersection_eq_symplecticBlockDiag
  refine even_abs_sig_add_null_of_even_card X.2 ?_ ω
  rw [← Fintype.card_congr e', Fintype.card_fin]
  exact even_two_mul g

/-- For any braid word `w : BraidWord (n + 1)` closing to a knot, `|σ_ω| + η_ω` is even. -/
theorem even_abs_signature_add_nullity_of_componentCount_eq_one {n : ℕ} (w : BraidWord (n + 1))
    (hc : (toMarkovQuotient ⟨n, w.toBraid⟩).componentCount = 1) (ω : ℂ) :
    Even (|tristramLevineSignature (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω| +
      (tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω : ℤ)) :=
  even_abs_sig_add_null_of_even_card w.seifertMatrix
    (even_card_seifertLoops_of_componentCount_eq_one w hc) ω

/-- **Tristram--Levine signature--nullity lower bound** on `seifertUnknottingNumber`. -/
theorem half_natAbs_signature_add_nullity_le_seifertUnknottingNumber
    (X : IntegralSquareMatrix) {ω : Circle} (hω : ω ≠ 1) :
    ((((tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω).natAbs +
      tristramLevineNullity (X.2.map ((↑) : ℤ → ℝ)) ω) / 2 : ℕ) : ℕ∞) ≤
      seifertUnknottingNumber X := by
  let f : IntegralSquareMatrix → ℤ := fun A ↦ |tristramLevineSignature
    (A.2.map ((↑) : ℤ → ℝ)) ω| + (tristramLevineNullity (A.2.map ((↑) : ℤ → ℝ)) ω : ℤ)
  have hnn : ∀ A, 0 ≤ f A := fun _ ↦ add_nonneg (abs_nonneg _) (Int.natCast_nonneg _)
  have hm := half_natAbs_le_seifertUnknottingNumber_of_step f (fun h ↦ by
      simp only [f]
      rw [SEquivalent.tristramLevineSignature_eq h ω,
        SEquivalent.tristramLevineNullity_eq h fun h1 ↦ hω (Circle.ext h1)])
    (fun h ↦ by rw [abs_of_nonneg (hnn _), abs_of_nonneg (hnn _)]; exact
      (le_abs_self _).trans (h.abs_signature_add_nullity_sub_le hω))
    (by simp [f]) X
  rwa [show (f X).natAbs = (tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω).natAbs +
      tristramLevineNullity (X.2.map ((↑) : ℤ → ℝ)) ω by
    simp only [f, Int.natAbs_add_of_nonneg (abs_nonneg _) (Int.natCast_nonneg _), Int.natAbs_abs,
      Int.natAbs_natCast]] at hm

/-- **Murasugi signature lower bound** on `seifertUnknottingNumber` for every `ω : ℂ`. -/
theorem half_natAbs_signature_le_seifertUnknottingNumber (X : IntegralSquareMatrix) (ω : ℂ) :
    (((tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω).natAbs / 2 : ℕ) : ℕ∞) ≤
      seifertUnknottingNumber X :=
  half_natAbs_le_seifertUnknottingNumber_of_step
    (fun A ↦ tristramLevineSignature (A.2.map ((↑) : ℤ → ℝ)) ω)
    (fun h ↦ SEquivalent.tristramLevineSignature_eq h ω)
    (fun h ↦ (abs_sub_abs_le_abs_sub _ _).trans (h.abs_signature_sub_le ω)) (by simp) X

/-- **Murasugi signature lower bound** on `braidUnknottingNumber` for every `ω : ℂ`. -/
theorem half_natAbs_signature_le_braidUnknottingNumber (x : MarkovQuotient) (ω : ℂ) :
    (((MarkovQuotient.tristramLevineSignature x ω).natAbs / 2 : ℕ) : ℕ∞) ≤
      braidUnknottingNumber x :=
  half_natAbs_le_braidUnknottingNumber_of_step (fun z ↦ MarkovQuotient.tristramLevineSignature z ω)
    (fun h ↦ (abs_sub_abs_le_abs_sub _ _).trans (h.abs_signature_sub_le ω)) (by
      rw [← show (⟨0, BraidWord.toBraid ([] : BraidWord 1)⟩ : MarkovBraid) = ⟨0, 1⟩ from by
        rw [BraidWord.toBraid_nil], MarkovQuotient.tristramLevineSignature_toMarkovQuotient,
        MarkovBraid.tristramLevineSignature_mk, show (BraidWord.seifertMatrix
        ([] : BraidWord 1)).map ((↑) : ℤ → ℝ) = 0 from Matrix.ext fun a ↦ IsEmpty.elim
        inferInstance a, tristramLevineSignature_zero_matrix]) x

/-- **Murasugi--Tristram signature lower bound** (`|σ_ω| / 2 ≤ u` and `(|σ_ω| + η_ω) / 2 ≤ u`). -/
theorem murasugiBound_halfAbsSignature_leUnknotting :
    (∀ (X : IntegralSquareMatrix) (ω : ℂ), (((tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ))
      ω).natAbs / 2 : ℕ) : ℕ∞) ≤ seifertUnknottingNumber X) ∧
    (∀ (X : IntegralSquareMatrix) {ω : Circle}, ω ≠ 1 → ((((tristramLevineSignature (X.2.map ((↑)
      : ℤ → ℝ)) ω).natAbs + tristramLevineNullity (X.2.map ((↑) : ℤ → ℝ)) ω) / 2 : ℕ) : ℕ∞) ≤
      seifertUnknottingNumber X) ∧ (∀ (x : MarkovQuotient) (ω : ℂ),
        (((MarkovQuotient.tristramLevineSignature x ω).natAbs / 2 : ℕ) : ℕ∞) ≤
          braidUnknottingNumber x) :=
  ⟨half_natAbs_signature_le_seifertUnknottingNumber, fun _ _ h ↦
    half_natAbs_signature_add_nullity_le_seifertUnknottingNumber _ h,
    half_natAbs_signature_le_braidUnknottingNumber⟩

end PaperLib.KnotTheory.ConcordanceUnknotLegend
