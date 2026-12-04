module

public import PaperLib.Logic.ReverseMathematics.ContinuityModel
public import PaperLib.Logic.ReverseMathematics.TypeCombinators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Baire-Space Continuity and Kohlenbach's Discontinuity Equivalence

This module develops sequential convergence, sequential continuity, and $\varepsilon$-$\delta$
continuity for type-$2$ functionals
$C : (\mathbb{N} \to \mathbb{N}) \to (\mathbb{N} \to \mathbb{N})$ over extensional finite-type
structures `TypeStructure`, together with Kohlenbach's equivalence between sequential and
$\varepsilon$-$\delta$ continuity over $\mathsf{RCA}_0^\omega$ and Grilliot's equivalence between
Kleene's $(\exists^2)$ and the existence of a discontinuous functional:

1. **Quantifier-free numerical choice and coded evaluation**: `TypeStructure.ModelsQFAC00`, its
   derivation from `TypeStructure.ModelsQFAC10`, and second-order graph coding
   `TypeStructure.IsRCA0Omega.isCodedFun_evalNat1`.
2. **Baire convergence and continuity**: `TypeStructure.TendstoBaire`, coordinatewise convergence
   `TypeStructure.TendstoBaire.tendsto_coord` and
   `TypeStructure.IsRCA0Omega.tendstoBaire_iff_coord_of_modelsBSigma2`, sequence composition
   `TypeStructure.compSeq`, sequential continuity `TypeStructure.IsSeqCont`, and
   $\varepsilon$-$\delta$ continuity `TypeStructure.IsEpsDeltaCont`.
3. **Sequential vs. $\varepsilon$-$\delta$ continuity**: over $\mathsf{RCA}_0^\omega$, sequential
   continuity coincides with $\varepsilon$-$\delta$ continuity via finite sequence-trace patching
   and quantifier-free choice (`TypeStructure.IsRCA0Omega.isSeqCont_iff_isEpsDeltaCont`).
4. **Discontinuity and $(\exists^2)$**: over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is
   equivalent both to the existence of a sequentially discontinuous type-$2$ functional and to the
   existence of an $\varepsilon$-$\delta$ discontinuous type-$2$ functional via Grilliot's trick
   (`TypeStructure.IsRCA0Omega.modelsExists2_tfae_discontinuous`), separated by the continuous
   Kleene--Kreisel model `TypeStructure.continuous` and the full set-theoretic model
   `TypeStructure.full`.

## Main declarations

- `TypeStructure.ModelsQFAC00`, `TypeStructure.modelsQFAC00_def`,
  `TypeStructure.modelsQFAC00_iff`, `TypeStructure.ModelsQFAC10.modelsQFAC00`,
  `TypeStructure.IsRCA0Omega.modelsQFAC00`, `TypeStructure.IsRCA0Omega.isCodedFun_evalNat1`.
- `TypeStructure.TendstoBaire`, `TypeStructure.tendstoBaire_def`,
  `TypeStructure.tendstoBaire_iff`, `TypeStructure.TendstoBaire.tendsto_coord`,
  `TypeStructure.IsRCA0Omega.tendstoBaire_iff_coord_of_modelsBSigma2`,
  `TypeStructure.compSeq`, `TypeStructure.app_compSeq`.
- `TypeStructure.IsSeqCont`, `TypeStructure.isSeqCont_def`, `TypeStructure.isSeqCont_iff`,
  `TypeStructure.isSeqCont_iff_tendstoBaire_compSeq`, `TypeStructure.IsEpsDeltaCont`,
  `TypeStructure.isEpsDeltaCont_def`, `TypeStructure.isEpsDeltaCont_iff`.
- `TypeStructure.IsEpsDeltaCont.isSeqCont`,
  `TypeStructure.IsRCA0Omega.isEpsDeltaCont_of_isSeqCont`,
  `TypeStructure.IsRCA0Omega.isSeqCont_iff_isEpsDeltaCont`.
- `TypeStructure.exists_not_isSeqCont_of_modelsExists2`,
  `TypeStructure.modelsExists2_of_exists_not_isSeqCont`,
  `TypeStructure.IsRCA0Omega.modelsExists2_iff_exists_not_isSeqCont`,
  `TypeStructure.IsRCA0Omega.modelsExists2_iff_exists_not_isEpsDeltaCont`,
  `TypeStructure.IsRCA0Omega.modelsExists2_tfae_discontinuous`,
  `TypeStructure.continuous_isSeqCont`, `TypeStructure.continuous_isEpsDeltaCont`,
  `TypeStructure.exists_not_isSeqCont_full`, `TypeStructure.exists_not_isEpsDeltaCont_full`.
-/

public section

open scoped SimpleType

namespace TypeStructure

section ChoiceAndCoding

/-- Quantifier-free numerical choice $\mathsf{QF\text{-}AC}^{0,0}$ on a finite-type structure `M`.
-/
@[expose] def ModelsQFAC00 (M : TypeStructure) : Prop :=
  ∀ P : M.carrier (.base ⇒ .base ⇒ .base),
    (∀ n : M.natCarrier, ∃ m : M.natCarrier,
      M.toNat (M.app (M.app P (M.ofNat n)) (M.ofNat m)) = 0) →
    ∃ f : M.carrier (.base ⇒ .base),
      ∀ n : M.natCarrier,
        M.toNat (M.app (M.app P (M.ofNat n)) (M.ofNat (M.evalNat1 f n))) = 0

/-- Definitional unfolding of `ModelsQFAC00`. -/
theorem modelsQFAC00_def (M : TypeStructure) :
    M.ModelsQFAC00 =
      (∀ P : M.carrier (.base ⇒ .base ⇒ .base),
        (∀ n : M.natCarrier, ∃ m : M.natCarrier,
          M.toNat (M.app (M.app P (M.ofNat n)) (M.ofNat m)) = 0) →
        ∃ f : M.carrier (.base ⇒ .base),
          ∀ n : M.natCarrier,
            M.toNat (M.app (M.app P (M.ofNat n)) (M.ofNat (M.evalNat1 f n))) = 0) := rfl

@[simp, grind =]
theorem modelsQFAC00_iff {M : TypeStructure} :
    M.ModelsQFAC00 ↔
      ∀ P : M.carrier (.base ⇒ .base ⇒ .base),
        (∀ n : M.natCarrier, ∃ m : M.natCarrier,
          M.toNat (M.app (M.app P (M.ofNat n)) (M.ofNat m)) = 0) →
        ∃ f : M.carrier (.base ⇒ .base),
          ∀ n : M.natCarrier,
            M.toNat (M.app (M.app P (M.ofNat n)) (M.ofNat (M.evalNat1 f n))) = 0 := Iff.rfl

/-- Over `HasCombinators`, quantifier-free choice $\mathsf{QF\text{-}AC}^{1,0}$ implies
$\mathsf{QF\text{-}AC}^{0,0}$ by evaluating type-$1$ inputs at $0$ and probing on constant
functions. -/
theorem ModelsQFAC10.modelsQFAC00 {M : TypeStructure} (hC : M.HasCombinators)
    (hAC10 : M.ModelsQFAC10) : M.ModelsQFAC00 := by
  intro P htot
  obtain ⟨f, hf⟩ := hAC10.exists_natFun hC P (fun n ↦ by simpa only [M.evalNat1_def] using htot n)
  exact ⟨f, fun n ↦ by simpa only [M.evalNat1_def] using hf n⟩

/-- Every model of $\mathsf{RCA}_0^\omega$ satisfies $\mathsf{QF\text{-}AC}^{0,0}$. -/
theorem IsRCA0Omega.modelsQFAC00 {M : TypeStructure} (hRCA : M.IsRCA0Omega) : M.ModelsQFAC00 := by
  obtain ⟨hC, _, _, hAC10, _⟩ := M.isRCA0Omega_iff.mp hRCA
  exact hAC10.modelsQFAC00 hC

/-- Every type-$1$ element `f : M.carrier (.base ⇒ .base)` in a model of $\mathsf{RCA}_0^\omega$
induces a coded second-order function `IsCodedFun M.natCarrier M.omegaModel (M.evalNat1 f)`. -/
theorem IsRCA0Omega.isCodedFun_evalNat1 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (f : M.carrier (.base ⇒ .base)) :
    IsCodedFun M.natCarrier M.omegaModel (M.evalNat1 f) := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  rw [isCodedFun_iff, M.mem_omegaModel_iff]
  let xTerm : CombTerm M [.base] .base := .app (.val (opMUnpair1 hC hA)) .here
  let χ : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC <| .app (.app (.val (opEqInd hA)) .here)
      (.app (.app (.val (opMPair hC hA)) xTerm) (.app (.val f) xTerm))).compile
  refine ⟨χ, fun p ↦ ?_⟩
  rw [Set.mem_ofPred_eq]
  simp only [χ, xTerm, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  have hx : M.app (opMUnpair1 hC hA) (M.ofNat p) = M.ofNat (ExpArith.mUnpair1 p) :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair1 hC hA hQF hI0, M.toNat_ofNat])
  rw [hx, ← M.ofNat_toNat (M.app f (M.ofNat (ExpArith.mUnpair1 p))),
    ← M.ofNat_toNat (M.app (M.app (opMPair hC hA) _) _), toNat_app_opMPair hC hA hQF,
    eval_opEqInd_eq_one_iff hA]
  exact ⟨fun ⟨x, hp⟩ ↦ by
      have hx' : ExpArith.mUnpair1 p = x := by rw [hp, ExpArith.mUnpair1_mPair hI0]
      simpa only [hx'] using hp,
    fun hp ↦ ⟨ExpArith.mUnpair1 p, hp⟩⟩

end ChoiceAndCoding

section BaireContinuityDefs

/-- Convergence of a sequence $G : 0 \to 0 \to 0$ to $g : 0 \to 0$ in the Baire metric on `M`: for
every prefix length $k$, eventually every $G_n$ agrees with $g$ on all coordinates $i < k$. -/
@[expose] def TendstoBaire (M : TypeStructure)
    (G : M.carrier (.base ⇒ .base ⇒ .base)) (g : M.carrier (.base ⇒ .base)) : Prop :=
  ∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n ≥ N, ∀ i < k,
    M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i

/-- Definitional unfolding of `TendstoBaire`. -/
theorem tendstoBaire_def (M : TypeStructure)
    (G : M.carrier (.base ⇒ .base ⇒ .base)) (g : M.carrier (.base ⇒ .base)) :
    M.TendstoBaire G g =
      (∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n ≥ N, ∀ i < k,
        M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i) := rfl

@[simp, grind =]
theorem tendstoBaire_iff {M : TypeStructure}
    {G : M.carrier (.base ⇒ .base ⇒ .base)} {g : M.carrier (.base ⇒ .base)} :
    M.TendstoBaire G g ↔
      ∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n ≥ N, ∀ i < k,
        M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i := Iff.rfl

/-- Baire convergence implies coordinatewise eventual stabilization at every index $i$. -/
theorem TendstoBaire.tendsto_coord {M : TypeStructure}
    {G : M.carrier (.base ⇒ .base ⇒ .base)} {g : M.carrier (.base ⇒ .base)}
    (h : M.TendstoBaire G g) (i : M.natCarrier) :
    ∃ N : M.natCarrier, ∀ n ≥ N, M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i := by
  obtain ⟨N, hN⟩ := h (i + 1)
  exact ⟨N, fun n hn ↦ hN n hn i (ExpArith.lt_add_one i)⟩

/-- Over $\mathsf{RCA}_0^\omega$ together with $\Sigma^0_2$-bounding on `M.omegaModel` (in
particular on every standard $\omega$-model over $\mathbb{N}$), Baire convergence is equivalent to
coordinatewise eventual stabilization. -/
theorem IsRCA0Omega.tendstoBaire_iff_coord_of_modelsBSigma2 {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (hB2 : ModelsBSigma 2 M.natCarrier M.omegaModel)
    (G : M.carrier (.base ⇒ .base ⇒ .base)) (g : M.carrier (.base ⇒ .base)) :
    M.TendstoBaire G g ↔
      ∀ i : M.natCarrier, ∃ N : M.natCarrier, ∀ n ≥ N,
        M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i := by
  refine ⟨fun h ↦ h.tendsto_coord, fun hcoord k ↦ ?_⟩
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  let eqAt : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC <| .app (.app (.val (opEqInd hA))
      (.app (.app (.val G) (.app (.val (opMUnpair1 hC hA)) .here))
        (.app (.val (opMUnpair2 hC hA)) .here)))
      (.app (.val g) (.app (.val (opMUnpair2 hC hA)) .here))).compile
  let A : Set M.natCarrier := {p | M.evalNat1 eqAt p = 1}
  have hA_mem : A ∈ M.omegaModel := M.mem_omegaModel_iff.mpr ⟨eqAt, fun _ ↦ Iff.rfl⟩
  have hA_iff : ∀ n i, ExpArith.mPair n i ∈ A ↔
      M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i := fun n i ↦ by
    change M.evalNat1 eqAt (ExpArith.mPair n i) = 1 ↔ _
    rw [M.evalNat1_def]
    simp only [eqAt, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    have h1 : M.app (opMUnpair1 hC hA) (M.ofNat (ExpArith.mPair n i)) = M.ofNat n :=
      M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair1 hC hA hQF hI0,
        ExpArith.mUnpair1_mPair hI0, M.toNat_ofNat])
    have h2 : M.app (opMUnpair2 hC hA) (M.ofNat (ExpArith.mPair n i)) = M.ofNat i :=
      M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair2 hC hA hQF hI0,
        ExpArith.mUnpair2_mPair hI0, M.toNat_ofNat])
    have hG_rw : M.app (M.app G (M.ofNat n)) (M.ofNat i) =
        M.ofNat (M.evalNat1 (M.app G (M.ofNat n)) i) :=
      (M.ofNat_toNat (M.app (M.app G (M.ofNat n)) (M.ofNat i))).symm
    have hg_rw : M.app g (M.ofNat i) = M.ofNat (M.evalNat1 g i) :=
      (M.ofNat_toNat (M.app g (M.ofNat i))).symm
    rw [h1, h2, hG_rw, hg_rw, eval_opEqInd_eq_one_iff hA]
  let φ : L2Formula 2 1 :=
    L2Formula.all (.imp (.le (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))
      (ExpArith.mPairMemFormula 0 (.var ⟨2, by omega⟩) (.var ⟨0, by omega⟩)))
  have hφ_pi1 : φ.IsPi 1 :=
    .all_isSigma0 (.imp (.le _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _))
  have hφ_iff : ∀ i N : M.natCarrier,
      φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 i) N) ![A] ↔
        ∀ n ≥ N, M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i := fun i N ↦ by
    simp only [φ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_le,
      ExpArith.holds_mPairMemFormula_iff hI0]
    refine forall_congr' fun n ↦ ?_
    have hv0 : (L2Term.var ⟨0, by omega⟩).eval
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i) N) n) = i := rfl
    have hv1 : (L2Term.var ⟨1, by omega⟩).eval
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i) N) n) = N := rfl
    have hv2 : (L2Term.var ⟨2, by omega⟩).eval
        (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i) N) n) = n := rfl
    have hS0 : (![A] : Fin 1 → Set M.natCarrier) 0 = A := rfl
    rw [hv0, hv1, hv2, hS0, hA_iff]
  obtain ⟨B, hB⟩ := hB2 φ (L2Formula.IsSigma.of_isPi hφ_pi1) Fin.elim0 ![A]
    (fun j ↦ by fin_cases j; exact hA_mem) k
    (fun i _ ↦ let ⟨N, hN⟩ := hcoord i; ⟨N, (hφ_iff i N).mpr hN⟩)
  refine ⟨B, fun n hn i hik ↦ ?_⟩
  obtain ⟨N, hNB, hN⟩ := hB i hik
  exact (hφ_iff i N).mp hN n (le_trans (le_of_lt hNB) hn)

/-- Post-composition of a sequence $G : 0 \to 0 \to 0$ with a type-$2$ functional
$C : (0 \to 0) \to (0 \to 0)$, yielding $n \mapsto C(G_n)$. -/
noncomputable def compSeq {M : TypeStructure} (hC : M.HasCombinators)
    (C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
    (G : M.carrier (.base ⇒ .base ⇒ .base)) : M.carrier (.base ⇒ .base ⇒ .base) :=
  M.app (M.app (combB hC .base (.base ⇒ .base) (.base ⇒ .base)) C) G

@[simp, grind =]
theorem app_compSeq {M : TypeStructure} (hC : M.HasCombinators)
    (C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
    (G : M.carrier (.base ⇒ .base ⇒ .base)) (x : M.carrier .base) :
    M.app (compSeq hC C G) x = M.app C (M.app G x) := by
  rw [compSeq, app_combB]

/-- Sequential continuity of a type-$2$ functional $C : (0 \to 0) \to (0 \to 0)$ in `M`: whenever
$G_n \to g$ in Baire space, $C(G_n) \to C(g)$ in Baire space. -/
@[expose] def IsSeqCont (M : TypeStructure)
    (C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ (g : M.carrier (.base ⇒ .base)) (G : M.carrier (.base ⇒ .base ⇒ .base)),
    M.TendstoBaire G g →
    ∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n ≥ N, ∀ j < k,
      M.evalNat1 (M.app C (M.app G (M.ofNat n))) j = M.evalNat1 (M.app C g) j

/-- Definitional unfolding of `IsSeqCont`. -/
theorem isSeqCont_def (M : TypeStructure)
    (C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) :
    M.IsSeqCont C =
      (∀ (g : M.carrier (.base ⇒ .base)) (G : M.carrier (.base ⇒ .base ⇒ .base)),
        M.TendstoBaire G g →
        ∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n ≥ N, ∀ j < k,
          M.evalNat1 (M.app C (M.app G (M.ofNat n))) j = M.evalNat1 (M.app C g) j) := rfl

@[simp, grind =]
theorem isSeqCont_iff {M : TypeStructure}
    {C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    M.IsSeqCont C ↔
      ∀ (g : M.carrier (.base ⇒ .base)) (G : M.carrier (.base ⇒ .base ⇒ .base)),
        M.TendstoBaire G g →
        ∀ k : M.natCarrier, ∃ N : M.natCarrier, ∀ n ≥ N, ∀ j < k,
          M.evalNat1 (M.app C (M.app G (M.ofNat n))) j = M.evalNat1 (M.app C g) j := Iff.rfl

/-- Under `HasCombinators`, `M.IsSeqCont C` is equivalent to preserving `TendstoBaire` under
`compSeq`. -/
theorem isSeqCont_iff_tendstoBaire_compSeq {M : TypeStructure} (hC : M.HasCombinators)
    {C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    M.IsSeqCont C ↔
      ∀ (g : M.carrier (.base ⇒ .base)) (G : M.carrier (.base ⇒ .base ⇒ .base)),
        M.TendstoBaire G g → M.TendstoBaire (compSeq hC C G) (M.app C g) := by
  simp only [isSeqCont_iff, tendstoBaire_iff, app_compSeq]

/-- Neighborhood ($\varepsilon$-$\delta$) continuity of a type-$2$ functional
$C : (0 \to 0) \to (0 \to 0)$ in `M`: for every input $g$ and output precision $k$, there exists an
input prefix length $n$ such that agreeing with $g$ below $n$ forces $C(h)$ to agree with $C(g)$
below $k$. -/
@[expose] def IsEpsDeltaCont (M : TypeStructure)
    (C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ (g : M.carrier (.base ⇒ .base)) (k : M.natCarrier),
    ∃ n : M.natCarrier, ∀ h : M.carrier (.base ⇒ .base),
      (∀ i < n, M.evalNat1 g i = M.evalNat1 h i) →
      ∀ j < k, M.evalNat1 (M.app C g) j = M.evalNat1 (M.app C h) j

/-- Definitional unfolding of `IsEpsDeltaCont`. -/
theorem isEpsDeltaCont_def (M : TypeStructure)
    (C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) :
    M.IsEpsDeltaCont C =
      (∀ (g : M.carrier (.base ⇒ .base)) (k : M.natCarrier),
        ∃ n : M.natCarrier, ∀ h : M.carrier (.base ⇒ .base),
          (∀ i < n, M.evalNat1 g i = M.evalNat1 h i) →
          ∀ j < k, M.evalNat1 (M.app C g) j = M.evalNat1 (M.app C h) j) := rfl

@[simp, grind =]
theorem isEpsDeltaCont_iff {M : TypeStructure}
    {C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    M.IsEpsDeltaCont C ↔
      ∀ (g : M.carrier (.base ⇒ .base)) (k : M.natCarrier),
        ∃ n : M.natCarrier, ∀ h : M.carrier (.base ⇒ .base),
          (∀ i < n, M.evalNat1 g i = M.evalNat1 h i) →
          ∀ j < k, M.evalNat1 (M.app C g) j = M.evalNat1 (M.app C h) j := Iff.rfl

end BaireContinuityDefs

section KohlenbachContinuityEquivalences

/-- Internal boolean test for prefix agreement below $n$: returns $1$ iff
$\forall i < n,\; f_1(i) = f_2(i)$, and $0$ otherwise. -/
private noncomputable def opAgreeLt {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base) :=
  let stepPred : CombTerm M [.base, .base ⇒ .base, .base ⇒ .base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.val (opImp01 hC hA))
        (.app (.app (.val (opLeInd hA))
          (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))) CombTerm.v1))
        (.app (.app (.val (opEqInd hA)) (.app CombTerm.v3 .here)) (.app CombTerm.v2 .here)))
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opBddAll hC hA)) stepPred) .here).compile

private theorem toNat_app_opAgreeLt_le {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (f₁ f₂ : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opAgreeLt hC hA) f₁) f₂) (M.ofNat n)) ≤ 1 := by
  simp only [opAgreeLt, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  exact toNat_app_opBddAll_le hC hA _ n

private theorem toNat_app_opAgreeLt_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (f₁ f₂ : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opAgreeLt hC hA) f₁) f₂) (M.ofNat n)) = 1 ↔
      ∀ i < n, M.evalNat1 f₁ i = M.evalNat1 f₂ i := by
  simp only [opAgreeLt, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  rw [toNat_app_opBddAll_eq_one_iff hC hA hQF]
  have step_iff : ∀ i : M.natCarrier,
      M.evalNat1 ((CombTerm.lam hC (.app (.val (opNot01 hC hA))
        (.app (.app (.val (opImp01 hC hA))
          (.app (.app (.val (opLeInd hA))
            (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))) CombTerm.v1))
          (.app (.app (.val (opEqInd hA)) (.app CombTerm.v3 .here))
            (.app CombTerm.v2 .here))))).eval
        ((M.ofNat n, f₂, f₁, PUnit.unit) : CombEnv M [.base, .base ⇒ .base, .base ⇒ .base])) i =
        0 ↔ (i < n → M.evalNat1 f₁ i = M.evalNat1 f₂ i) := fun i ↦ by
    rw [M.evalNat1_def]
    simp only [CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, CombTerm.eval_v3, app_opAdd]
    set v₁ := M.evalNat1 f₁ i
    set v₂ := M.evalNat1 f₂ i
    have hf₁ : M.app f₁ (M.ofNat i) = M.ofNat v₁ := (M.ofNat_toNat (M.app f₁ (M.ofNat i))).symm
    have hf₂ : M.app f₂ (M.ofNat i) = M.ofNat v₂ := (M.ofNat_toNat (M.app f₂ (M.ofNat i))).symm
    rw [hf₁, hf₂,
      ← M.ofNat_toNat (M.app (M.app (opLeInd hA) _) _),
      ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _),
      ← M.ofNat_toNat (M.app (M.app (opImp01 hC hA) _) _),
      ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
    have hle_imp := toNat_app_opImp01_le hC hA
      (M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (i + 1))) (M.ofNat n)))
      (M.toNat (M.app (M.app (opEqInd hA) (M.ofNat v₁)) (M.ofNat v₂)))
    have hnz_imp : ∀ a : M.natCarrier, a ≤ 1 → (a ≠ 0 ↔ a = 1) := fun a ha ↦
      ⟨eq_one_of_le_one_of_ne_zero ha, fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [hnz_imp _ hle_imp, toNat_app_opImp01_eq_one_iff hC hA,
      hnz_imp _ (eval_opLeInd_le hA _ _), eval_opLeInd_eq_one_iff hA, ExpArith.add_one_le_iff,
      hnz_imp _ (eval_opEqInd_le hA _ _), eval_opEqInd_eq_one_iff hA]
  exact ⟨fun hall i hi ↦ (step_iff i).mp (hall i (le_of_lt hi)) hi,
    fun hall i _ ↦ (step_iff i).mpr (hall i)⟩

private theorem toNat_app_opAgreeLt_eq_zero_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (f₁ f₂ : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opAgreeLt hC hA) f₁) f₂) (M.ofNat n)) = 0 ↔
      ¬ ∀ i < n, M.evalNat1 f₁ i = M.evalNat1 f₂ i := by
  have hle := toNat_app_opAgreeLt_le hC hA f₁ f₂ n
  have h1 := toNat_app_opAgreeLt_eq_one_iff hC hA hQF f₁ f₂ n
  exact ⟨fun h0 hall ↦ zero_ne_one (h0.symm.trans (h1.mpr hall)),
    fun hnot ↦ eq_zero_of_le_one_of_ne_one hle (mt h1.mp hnot)⟩

/-- Every $\varepsilon$-$\delta$ continuous type-$2$ functional is sequentially continuous on any
`TypeStructure`. -/
theorem IsEpsDeltaCont.isSeqCont {M : TypeStructure}
    {C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} (hED : M.IsEpsDeltaCont C) :
    M.IsSeqCont C := by
  intro g G hTendsto k
  obtain ⟨m, hm⟩ := hED g k
  obtain ⟨N, hN⟩ := hTendsto m
  exact ⟨N, fun n hn j hj ↦ (hm (M.app G (M.ofNat n)) (fun i hi ↦ (hN n hn i hi).symm) j hj).symm⟩

/-- Uniform finite-patch sequence `patchSeq g p i`: decodes `p` as `(K, (m, c))` and outputs
`seqAt K c (i + 1)` for `i < m` and `g i` otherwise. -/
private noncomputable def patchSeq {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (g : M.carrier (.base ⇒ .base)) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  let tK : CombTerm M [.base, .base] .base := .app (.val (opMUnpair1 hC hA)) CombTerm.v1
  let tQ : CombTerm M [.base, .base] .base := .app (.val (opMUnpair2 hC hA)) CombTerm.v1
  let tM : CombTerm M [.base, .base] .base := .app (.val (opMUnpair1 hC hA)) tQ
  let tC : CombTerm M [.base, .base] .base := .app (.val (opMUnpair2 hC hA)) tQ
  let iPlus1 : CombTerm M [.base, .base] .base :=
    .app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1))
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.app (.val (opIte01 hC hA)) (.app (.app (.val (opLeInd hA)) iPlus1) tM))
      (.app (.app (.app (.val (opSeqAt hC hA)) tK) tC) iPlus1))
      (.app (.val g) .here)).compile

private theorem evalNat1_patchSeq {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (g : M.carrier (.base ⇒ .base))
    (p i : M.natCarrier) :
    M.evalNat1 (M.app (patchSeq hC hA g) (M.ofNat p)) i =
      if i < ExpArith.mUnpair1 (ExpArith.mUnpair2 p) then
        ExpArith.seqAt (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 (ExpArith.mUnpair2 p)) (i + 1)
      else M.evalNat1 g i := by
  classical
  simp only [patchSeq, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
  have hK : M.app (opMUnpair1 hC hA) (M.ofNat p) = M.ofNat (ExpArith.mUnpair1 p) :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair1 hC hA hQF hI0, M.toNat_ofNat])
  have hQ : M.app (opMUnpair2 hC hA) (M.ofNat p) = M.ofNat (ExpArith.mUnpair2 p) :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair2 hC hA hQF hI0, M.toNat_ofNat])
  set q := ExpArith.mUnpair2 p
  have hM : M.app (opMUnpair1 hC hA) (M.ofNat q) = M.ofNat (ExpArith.mUnpair1 q) :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair1 hC hA hQF hI0, M.toNat_ofNat])
  have hCo : M.app (opMUnpair2 hC hA) (M.ofNat q) = M.ofNat (ExpArith.mUnpair2 q) :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair2 hC hA hQF hI0, M.toNat_ofNat])
  have hg_rw : M.app g (M.ofNat i) = M.ofNat (M.evalNat1 g i) := by
    rw [M.evalNat1_def, M.ofNat_toNat]
  rw [hK, hQ, hM, hCo,
    ← M.ofNat_toNat (M.app (M.app (M.app (opSeqAt hC hA) _) _) _),
    toNat_app_opSeqAt hC hA hQF hI0, hg_rw]
  split_ifs with hi
  · have hcond : M.app (M.app (opLeInd hA) (M.ofNat (i + 1))) (M.ofNat (ExpArith.mUnpair1 q)) =
        M.ofNat 1 := M.toNat_inj.mp (by
      rw [(eval_opLeInd_eq_one_iff hA _ _).mpr (ExpArith.add_one_le_iff.mpr hi), M.toNat_ofNat])
    rw [hcond, toNat_app_opIte01_of_ne_zero hC hA one_ne_zero]
  · have hcond : M.app (M.app (opLeInd hA) (M.ofNat (i + 1))) (M.ofNat (ExpArith.mUnpair1 q)) =
        M.ofNat 0 := M.toNat_inj.mp (by
      rw [eq_zero_of_le_one_of_ne_one (eval_opLeInd_le hA _ _)
        (mt (eval_opLeInd_eq_one_iff hA _ _).mp (mt ExpArith.add_one_le_iff.mp hi)),
        M.toNat_ofNat])
    rw [hcond, toNat_app_opIte01_zero, M.evalNat1_def, M.toNat_ofNat]

/-- Over $\mathsf{RCA}_0^\omega$, every sequentially continuous type-$2$ functional is
$\varepsilon$-$\delta$ continuous. -/
theorem IsRCA0Omega.isEpsDeltaCont_of_isSeqCont {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} (hSeq : M.IsSeqCont C) :
    M.IsEpsDeltaCont C := by
  classical
  obtain ⟨hC, hA, hQF, hAC10, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hRCA0 : ModelsRCA0 M.natCarrier M.omegaModel := hRCA.modelsRCA0
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA0.1.1
  have hAC00 : M.ModelsQFAC00 := hAC10.modelsQFAC00 hC
  by_contra hnotED
  rw [isEpsDeltaCont_iff] at hnotED
  push Not at hnotED
  obtain ⟨g, k, hfail⟩ := hnotED
  let pat := patchSeq hC hA g
  have hex_patch : ∀ n : M.natCarrier, ∃ p : M.natCarrier,
      (∀ i < n, M.evalNat1 g i = M.evalNat1 (M.app pat (M.ofNat p)) i) ∧
        ¬ ∀ j < k, M.evalNat1 (M.app C g) j =
          M.evalNat1 (M.app C (M.app pat (M.ofNat p))) j := fun n ↦ by
    obtain ⟨h, hgh, hCh⟩ := hfail n
    let U : M.carrier (.base ⇒ .base ⇒ .base) :=
      (CombTerm.lam hC <| CombTerm.lam hC <|
        .app (.app (.app (.val (opIte01 hC hA))
          (.app (.app (.val (opLeInd hA))
            (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))) CombTerm.v1))
          (.app (.val h) .here)) (.app (.val g) .here)).compile
    have hU_eval : ∀ m i : M.natCarrier, M.evalNat1 (M.app U (M.ofNat m)) i =
        if i < m then M.evalNat1 h i else M.evalNat1 g i := fun m i ↦ by
      rw [M.evalNat1_def]
      simp only [U, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
      have hh_rw : M.app h (M.ofNat i) = M.ofNat (M.evalNat1 h i) :=
        (M.ofNat_toNat (M.app h (M.ofNat i))).symm
      have hg_rw : M.app g (M.ofNat i) = M.ofNat (M.evalNat1 g i) :=
        (M.ofNat_toNat (M.app g (M.ofNat i))).symm
      rw [hh_rw, hg_rw]
      split_ifs with him
      · have hc : M.app (M.app (opLeInd hA) (M.ofNat (i + 1))) (M.ofNat m) = M.ofNat 1 :=
          M.toNat_inj.mp (by
            rw [(eval_opLeInd_eq_one_iff hA _ _).mpr (ExpArith.add_one_le_iff.mpr him),
              M.toNat_ofNat])
        rw [hc, toNat_app_opIte01_of_ne_zero hC hA one_ne_zero]
      · have hc : M.app (M.app (opLeInd hA) (M.ofNat (i + 1))) (M.ofNat m) = M.ofNat 0 :=
          M.toNat_inj.mp (by
            rw [eq_zero_of_le_one_of_ne_one (eval_opLeInd_le hA _ _)
              (mt (eval_opLeInd_eq_one_iff hA _ _).mp (mt ExpArith.add_one_le_iff.mp him)),
              M.toNat_ofNat])
        rw [hc, toNat_app_opIte01_zero]
    have hU_tendsto : M.TendstoBaire U h := fun k' ↦
      ⟨k', fun m hm i hik ↦ by
        rw [hU_eval]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd (lt_of_lt_of_le hik hm) hnot⟩
    obtain ⟨m₀, hm₀⟩ := hSeq h U hU_tendsto k
    have hUm₀_dis : ¬ ∀ j < k, M.evalNat1 (M.app C g) j =
        M.evalNat1 (M.app C (M.app U (M.ofNat m₀))) j := fun heq ↦ by
      obtain ⟨j, hj, hne⟩ := hCh
      exact hne ((heq j hj).trans (hm₀ m₀ le_rfl j hj))
    let hUnp : M.carrier (.base ⇒ .base) :=
      (CombTerm.lam hC (.app (.val h) (.app (.val (opMUnpair1 hC hA)) .here))).compile
    have hstep_coded : IsCodedFun M.natCarrier M.omegaModel
        (fun p ↦ M.evalNat1 h (ExpArith.mUnpair1 p)) := by
      have heq_fn : (fun p ↦ M.evalNat1 h (ExpArith.mUnpair1 p)) = M.evalNat1 hUnp := by
        ext p; simp only [hUnp, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app,
          CombTerm.eval_val, CombTerm.eval_here]
        have hunp : M.app (opMUnpair1 hC hA) (M.ofNat p) = M.ofNat (ExpArith.mUnpair1 p) :=
          M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMUnpair1 hC hA hQF hI0,
            M.toNat_ofNat])
        rw [hunp]
      rw [heq_fn]; exact hRCA.isCodedFun_evalNat1 hUnp
    obtain ⟨K₀, c₀, _, _, htrace⟩ := hRCA0.exists_primRec_trace
      (fun i _ ↦ M.evalNat1 h i) hstep_coded 0 m₀
    let p₀ := ExpArith.mPair K₀ (ExpArith.mPair m₀ c₀)
    have hpat_eq : M.app pat (M.ofNat p₀) = M.app U (M.ofNat m₀) := by
      refine M.ext_evalNat1 fun i ↦ ?_
      rw [evalNat1_patchSeq hC hA hQF hI0, hU_eval]
      simp only [p₀, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      split_ifs with hi
      · exact htrace i hi
      · rfl
    refine ⟨p₀, fun i hi ↦ ?_, by rwa [hpat_eq]⟩
    rw [hpat_eq, hU_eval]
    split_ifs
    · exact hgh i hi
    · rfl
  let P : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
        (.app (.app (.app (.val (opAgreeLt hC hA)) (.val g)) (.app (.val pat) .here)) CombTerm.v1))
        (.app (.val (opNot01 hC hA))
          (.app (.app (.app (.val (opAgreeLt hC hA)) (.val (M.app C g)))
            (.app (.val C) (.app (.val pat) .here))) (.val (M.ofNat k)))))).compile
  have hP_iff : ∀ n p : M.natCarrier,
      M.toNat (M.app (M.app P (M.ofNat n)) (M.ofNat p)) = 0 ↔
        (∀ i < n, M.evalNat1 g i = M.evalNat1 (M.app pat (M.ofNat p)) i) ∧
          ¬ ∀ j < k, M.evalNat1 (M.app C g) j =
            M.evalNat1 (M.app C (M.app pat (M.ofNat p))) j := fun n p ↦ by
    simp only [P, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      CombTerm.eval_v1]
    set a1 := M.toNat (M.app (M.app (M.app (opAgreeLt hC hA) g) (M.app pat (M.ofNat p)))
      (M.ofNat n))
    set a2 := M.toNat (M.app (M.app (M.app (opAgreeLt hC hA) (M.app C g))
      (M.app C (M.app pat (M.ofNat p)))) (M.ofNat k))
    have hb2 : M.app (opNot01 hC hA) (M.ofNat a2) = M.ofNat (M.evalNat1 (opNot01 hC hA) a2) :=
      (M.ofNat_toNat (M.app (opNot01 hC hA) (M.ofNat a2))).symm
    rw [show M.app (M.app (M.app (opAgreeLt hC hA) g) (M.app pat (M.ofNat p))) (M.ofNat n) =
        M.ofNat a1 from (M.ofNat_toNat _).symm,
      show M.app (M.app (M.app (opAgreeLt hC hA) (M.app C g))
        (M.app C (M.app pat (M.ofNat p)))) (M.ofNat k) = M.ofNat a2 from (M.ofNat_toNat _).symm,
      hb2, ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) _) _), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff]
    have hand_le := toNat_app_opAnd01_le hC hA a1 (M.evalNat1 (opNot01 hC hA) a2)
    have hnz_iff : ∀ x : M.natCarrier, x ≤ 1 → (x ≠ 0 ↔ x = 1) := fun x hx ↦
      ⟨eq_one_of_le_one_of_ne_zero hx, fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [hnz_iff _ hand_le, toNat_app_opAnd01_eq_one_iff hC hA,
      hnz_iff _ (toNat_app_opAgreeLt_le hC hA _ _ _), toNat_app_opAgreeLt_eq_one_iff hC hA hQF,
      hnz_iff _ (evalNat1_opNot01_le hC hA _), evalNat1_opNot01_eq_one_iff hC hA,
      toNat_app_opAgreeLt_eq_zero_iff hC hA hQF]
  obtain ⟨pSeq, hpSeq⟩ := hAC00 P (fun n ↦ let ⟨p, hp⟩ := hex_patch n; ⟨p, (hP_iff n p).mpr hp⟩)
  let H : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (M.app (combB hC .base .base (.base ⇒ .base)) pat) pSeq
  have hH_app : ∀ n : M.natCarrier, M.app H (M.ofNat n) =
      M.app pat (M.ofNat (M.evalNat1 pSeq n)) := fun n ↦ by
    simp only [H, app_combB, M.evalNat1_def, M.ofNat_toNat]
  have hH_tendsto : M.TendstoBaire H g := fun m ↦ ⟨m, fun n hn i him ↦ by
    rw [hH_app]
    exact (((hP_iff n (M.evalNat1 pSeq n)).mp (hpSeq n)).1 i (lt_of_lt_of_le him hn)).symm⟩
  obtain ⟨N, hN⟩ := hSeq g H hH_tendsto k
  have hdis := ((hP_iff N (M.evalNat1 pSeq N)).mp (hpSeq N)).2
  exact hdis fun j hj ↦ by rw [← hH_app]; exact (hN N le_rfl j hj).symm

/-- Over $\mathsf{RCA}_0^\omega$, sequential continuity and $\varepsilon$-$\delta$ continuity
coincide for all type-$2$ functionals $C : (0 \to 0) \to (0 \to 0)$. -/
theorem IsRCA0Omega.isSeqCont_iff_isEpsDeltaCont {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    M.IsSeqCont C ↔ M.IsEpsDeltaCont C :=
  ⟨hRCA.isEpsDeltaCont_of_isSeqCont, IsEpsDeltaCont.isSeqCont⟩

/-- Over `HasCombinators` and `HasArithOps`, Kleene's $(\exists^2)$ constructs a sequentially
discontinuous type-$2$ functional $f \mapsto \lambda \_.\; \exists^2(f)$. -/
theorem exists_not_isSeqCont_of_modelsExists2 {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hE2 : M.ModelsExists2) :
    ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsSeqCont C := by
  obtain ⟨E, _, hE_zero⟩ := hE2
  let C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| .app (.val E) CombTerm.v1).compile
  have hC_eval : ∀ f j, M.evalNat1 (M.app C f) j = M.evalApp2 E f := fun f j ↦ by
    simp only [C, M.evalNat1_def, M.evalApp2_def, CombTerm.compile_lam2, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_v1]
  let g : M.carrier (.base ⇒ .base) := M.app (combK hC .base .base) (M.ofNat 1)
  have hg_eval : ∀ i, M.evalNat1 g i = 1 := fun i ↦ by
    simp only [g, M.evalNat1_def, app_combK, M.toNat_ofNat]
  let G : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opEqInd hA)) .here) CombTerm.v1)).compile
  have hG_eval : ∀ n i, M.evalNat1 (M.app G (M.ofNat n)) i = 0 ↔ i = n := fun n i ↦ by
    simp only [G, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1]
    rw [← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.ofNat i)) (M.ofNat n)), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff]
    exact ⟨fun hnz ↦ (eval_opEqInd_eq_one_iff hA i n).mp
        (eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA i n) hnz),
      fun heq ↦ by rw [(eval_opEqInd_eq_one_iff hA i n).mpr heq]; exact one_ne_zero⟩
  have hG_ne : ∀ n i, i ≠ n → M.evalNat1 (M.app G (M.ofNat n)) i = 1 := fun n i hne ↦ by
    simp only [G, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1]
    have h0 : M.toNat (M.app (M.app (opEqInd hA) (M.ofNat i)) (M.ofNat n)) = 0 :=
      eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA i n)
        (mt (eval_opEqInd_eq_one_iff hA i n).mp hne)
    rw [← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.ofNat i)) (M.ofNat n)), h0,
      ← M.evalNat1_def, (evalNat1_opNot01_eq_one_iff hC hA 0).mpr rfl]
  have hTendsto : M.TendstoBaire G g := fun k ↦ ⟨k, fun n hn i hik ↦ by
    rw [hG_ne n i (ne_of_lt (lt_of_lt_of_le hik hn)), hg_eval]⟩
  refine ⟨C, fun hSeq ↦ ?_⟩
  obtain ⟨N, hN⟩ := hSeq g G hTendsto 1
  have hEN : M.evalApp2 E (M.app G (M.ofNat N)) = 0 :=
    (hE_zero _).mpr ⟨N, (hG_eval N N).mpr rfl⟩
  have hEg : M.evalApp2 E g ≠ 0 :=
    mt (hE_zero g).mp fun ⟨n, hn⟩ ↦ one_ne_zero ((hg_eval n).symm.trans hn)
  have heq := hN N le_rfl 0 zero_lt_one
  rw [hC_eval, hC_eval, hEN] at heq
  exact hEg heq.symm

/-- Grilliot's trick: over `HasCombinators`, `HasArithOps`, `ModelsQFIA`, and `ModelsQFAC10`, the
existence of a sequentially discontinuous type-$2$ functional implies Kleene's $(\exists^2)$. -/
theorem modelsExists2_of_exists_not_isSeqCont {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) (hAC10 : M.ModelsQFAC10)
    (hDis : ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsSeqCont C) :
    M.ModelsExists2 := by
  obtain ⟨C, hnotSeq⟩ := hDis
  rw [isSeqCont_iff] at hnotSeq
  push Not at hnotSeq
  obtain ⟨g, G, hTendsto, k, hfail⟩ := hnotSeq
  have hAC00 : M.ModelsQFAC00 := hAC10.modelsQFAC00 hC
  let P : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opAnd01 hC hA))
        (.app (.app (.app (.val (opAgreeLt hC hA)) (.app (.val G) .here)) (.val g)) CombTerm.v1))
        (.app (.val (opNot01 hC hA))
          (.app (.app (.app (.val (opAgreeLt hC hA))
            (.app (.val C) (.app (.val G) .here)))
            (.val (M.app C g))) (.val (M.ofNat k)))))).compile
  have hP_iff : ∀ m n : M.natCarrier,
      M.toNat (M.app (M.app P (M.ofNat m)) (M.ofNat n)) = 0 ↔
        (∀ i < m, M.evalNat1 (M.app G (M.ofNat n)) i = M.evalNat1 g i) ∧
          ¬ ∀ j < k, M.evalNat1 (M.app C (M.app G (M.ofNat n))) j =
            M.evalNat1 (M.app C g) j := fun m n ↦ by
    simp only [P, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      CombTerm.eval_v1]
    set a1 := M.toNat (M.app (M.app (M.app (opAgreeLt hC hA) (M.app G (M.ofNat n))) g) (M.ofNat m))
    set a2 := M.toNat (M.app (M.app (M.app (opAgreeLt hC hA) (M.app C (M.app G (M.ofNat n))))
      (M.app C g)) (M.ofNat k))
    have hb2 : M.app (opNot01 hC hA) (M.ofNat a2) = M.ofNat (M.evalNat1 (opNot01 hC hA) a2) :=
      (M.ofNat_toNat (M.app (opNot01 hC hA) (M.ofNat a2))).symm
    rw [show M.app (M.app (M.app (opAgreeLt hC hA) (M.app G (M.ofNat n))) g) (M.ofNat m) =
        M.ofNat a1 from (M.ofNat_toNat _).symm,
      show M.app (M.app (M.app (opAgreeLt hC hA) (M.app C (M.app G (M.ofNat n))))
        (M.app C g)) (M.ofNat k) = M.ofNat a2 from (M.ofNat_toNat _).symm,
      hb2, ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) _) _), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff]
    have hand_le := toNat_app_opAnd01_le hC hA a1 (M.evalNat1 (opNot01 hC hA) a2)
    have hnz_iff : ∀ x : M.natCarrier, x ≤ 1 → (x ≠ 0 ↔ x = 1) := fun x hx ↦
      ⟨eq_one_of_le_one_of_ne_zero hx, fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [hnz_iff _ hand_le, toNat_app_opAnd01_eq_one_iff hC hA,
      hnz_iff _ (toNat_app_opAgreeLt_le hC hA _ _ _), toNat_app_opAgreeLt_eq_one_iff hC hA hQF,
      hnz_iff _ (evalNat1_opNot01_le hC hA _), evalNat1_opNot01_eq_one_iff hC hA,
      toNat_app_opAgreeLt_eq_zero_iff hC hA hQF]
  obtain ⟨idx, hidx⟩ := hAC00 P fun m ↦ by
    obtain ⟨N, hN⟩ := hTendsto m
    obtain ⟨n, hnN, j, hj, hne⟩ := hfail N
    exact ⟨n, (hP_iff m n).mpr ⟨hN n hnN, fun hall ↦ hne (hall j hj)⟩⟩
  let G' : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (M.app (combB hC .base .base (.base ⇒ .base)) G) idx
  have hG'_agree : ∀ m i, i < m →
      M.evalNat1 (M.app G' (M.ofNat m)) i = M.evalNat1 g i := fun m i him ↦ by
    have hp := (hP_iff m (M.evalNat1 idx m)).mp (hidx m)
    simpa only [G', app_combB, M.evalNat1_def, M.ofNat_toNat] using hp.1 i him
  have hG'_dis : ∀ m, ¬ ∀ j < k,
      M.evalNat1 (M.app C (M.app G' (M.ofNat m))) j = M.evalNat1 (M.app C g) j := fun m ↦ by
    have hp := (hP_iff m (M.evalNat1 idx m)).mp (hidx m)
    simpa only [G', app_combB, M.evalNat1_def, M.ofNat_toNat] using hp.2
  let J : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.app (.val (opIte01 hC hA))
        (.app (.app (.val (opBddEx hC hA)) CombTerm.v1) .here))
        (.app (.app (.val G') (.app (.app (.val (opBddMin hC hA)) CombTerm.v1) .here)) .here))
        (.app (.val g) .here)).compile
  have hJ_no_zero : ∀ h : M.carrier (.base ⇒ .base), (∀ x, M.evalNat1 h x ≠ 0) → M.app J h = g :=
    fun h hno ↦ M.ext_evalNat1 fun j ↦ by
      rw [M.evalNat1_def]
      simp only [J, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1]
      have hex0 : M.app (M.app (opBddEx hC hA) h) (M.ofNat j) = M.ofNat 0 :=
        M.toNat_inj.mp (by rw [(toNat_app_opBddEx_eq_zero_iff hC hA hQF h j).mpr
          (fun t _ ↦ hno t), M.toNat_ofNat])
      have hg_rw : M.app g (M.ofNat j) = M.ofNat (M.evalNat1 g j) :=
        (M.ofNat_toNat (M.app g (M.ofNat j))).symm
      rw [hex0, ← M.ofNat_toNat (M.app (M.app G' _) (M.ofNat j)),
        hg_rw, toNat_app_opIte01_zero]
  have hJ_has_zero : ∀ (h : M.carrier (.base ⇒ .base)) (x₀ : M.natCarrier),
      M.evalNat1 h x₀ = 0 →
      ∃ i₀ : M.natCarrier, M.app J h = M.app G' (M.ofNat i₀) := fun h x₀ hx₀ ↦ by
    let i₀ := M.toNat (M.app (M.app (opBddMin hC hA) h) (M.ofNat x₀))
    obtain ⟨_, hi₀_min, hi₀_iff, _⟩ := opBddMin_spec hC hA hQF h x₀
    have hi₀_zero : M.evalNat1 h i₀ = 0 := hi₀_iff.mpr ⟨x₀, le_rfl, hx₀⟩
    refine ⟨i₀, M.ext_evalNat1 fun j ↦ ?_⟩
    rw [M.evalNat1_def]
    simp only [J, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1]
    have hg_rw : M.app g (M.ofNat j) = M.ofNat (M.evalNat1 g j) :=
      (M.ofNat_toNat (M.app g (M.ofNat j))).symm
    rcases lt_or_ge j i₀ with hlt | hge
    · have hex0 : M.app (M.app (opBddEx hC hA) h) (M.ofNat j) = M.ofNat 0 :=
        M.toNat_inj.mp (by rw [(toNat_app_opBddEx_eq_zero_iff hC hA hQF h j).mpr
          (fun t htj ↦ hi₀_min t (lt_of_le_of_lt htj hlt)), M.toNat_ofNat])
      rw [hex0, ← M.ofNat_toNat (M.app (M.app G' _) (M.ofNat j)),
        hg_rw, toNat_app_opIte01_zero]
      exact (hG'_agree i₀ j hlt).symm
    · have hex1 : M.app (M.app (opBddEx hC hA) h) (M.ofNat j) = M.ofNat 1 :=
        M.toNat_inj.mp (by rw [(toNat_app_opBddEx_eq_one_iff hC hA hQF h j).mpr
          ⟨i₀, hge, hi₀_zero⟩, M.toNat_ofNat])
      let mj := M.toNat (M.app (M.app (opBddMin hC hA) h) (M.ofNat j))
      obtain ⟨_, hmj_min, hmj_iff, _⟩ := opBddMin_spec hC hA hQF h j
      have hmj_zero : M.evalNat1 h mj = 0 := hmj_iff.mpr ⟨i₀, hge, hi₀_zero⟩
      have hmj_eq : mj = i₀ := by
        rcases lt_trichotomy mj i₀ with h1 | h2 | h3
        · exact absurd hmj_zero (hi₀_min mj h1)
        · exact h2
        · exact absurd hi₀_zero (hmj_min i₀ h3)
      have hmin_rw : M.app (M.app (opBddMin hC hA) h) (M.ofNat j) = M.ofNat i₀ :=
        M.toNat_inj.mp (by rw [M.toNat_ofNat]; exact hmj_eq)
      have hG'_rw : M.app (M.app G' (M.ofNat i₀)) (M.ofNat j) =
          M.ofNat (M.evalNat1 (M.app G' (M.ofNat i₀)) j) :=
        (M.ofNat_toNat (M.app (M.app G' (M.ofNat i₀)) (M.ofNat j))).symm
      rw [hex1, hmin_rw, hG'_rw, hg_rw, toNat_app_opIte01_of_ne_zero hC hA one_ne_zero]
  let E : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (CombTerm.lam hC <|
      .app (.app (.app (.val (opAgreeLt hC hA))
        (.app (.val C) (.app (.val J) .here))) (.val (M.app C g))) (.val (M.ofNat k))).compile
  refine ⟨E, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [E, M.evalApp2_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    exact toNat_app_opAgreeLt_le hC hA _ _ k
  · simp only [E, M.evalApp2_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    rw [toNat_app_opAgreeLt_eq_zero_iff hC hA hQF]
    refine ⟨fun hdis ↦ by_contra fun hno ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ ?_⟩
    · push Not at hno
      rw [hJ_no_zero h hno] at hdis
      exact hdis fun _ _ ↦ rfl
    · obtain ⟨i₀, hi₀⟩ := hJ_has_zero h x₀ hx₀
      rw [hi₀]; exact hG'_dis i₀

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ holds if and only if there exists a
sequentially discontinuous type-$2$ functional in `M`. -/
theorem IsRCA0Omega.modelsExists2_iff_exists_not_isSeqCont {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔
      ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsSeqCont C := by
  obtain ⟨hC, hA, hQF, hAC10, _⟩ := M.isRCA0Omega_iff.mp hRCA
  exact ⟨exists_not_isSeqCont_of_modelsExists2 hC hA,
    modelsExists2_of_exists_not_isSeqCont hC hA hQF hAC10⟩

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ holds if and only if there exists an
$\varepsilon$-$\delta$ discontinuous type-$2$ functional in `M`. -/
theorem IsRCA0Omega.modelsExists2_iff_exists_not_isEpsDeltaCont {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔
      ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsEpsDeltaCont C :=
  hRCA.modelsExists2_iff_exists_not_isSeqCont.trans
    (exists_congr fun _ ↦ not_congr hRCA.isSeqCont_iff_isEpsDeltaCont)

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$, the existence of a sequentially
discontinuous type-$2$ functional, and the existence of an $\varepsilon$-$\delta$ discontinuous
type-$2$ functional are pairwise equivalent. -/
theorem IsRCA0Omega.modelsExists2_tfae_discontinuous {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2,
      ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsSeqCont C,
      ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsEpsDeltaCont C] := by
  tfae_have 1 ↔ 2 := hRCA.modelsExists2_iff_exists_not_isSeqCont
  tfae_have 2 ↔ 3 := exists_congr fun _ ↦ not_congr hRCA.isSeqCont_iff_isEpsDeltaCont
  tfae_finish

/-- Every type-$2$ functional in the Kleene--Kreisel continuous model `TypeStructure.continuous`
is sequentially continuous. -/
theorem continuous_isSeqCont
    (C : continuous.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) :
    continuous.IsSeqCont C := by
  by_contra hnot
  exact continuous_not_modelsExists2
    (continuous_isRCA0Omega.modelsExists2_iff_exists_not_isSeqCont.mpr ⟨C, hnot⟩)

/-- Every type-$2$ functional in `TypeStructure.continuous` is $\varepsilon$-$\delta$ continuous. -/
theorem continuous_isEpsDeltaCont
    (C : continuous.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) :
    continuous.IsEpsDeltaCont C :=
  continuous_isRCA0Omega.isSeqCont_iff_isEpsDeltaCont.mp (continuous_isSeqCont C)

/-- The full standard type structure `TypeStructure.full` admits a sequentially discontinuous
type-$2$ functional. -/
theorem exists_not_isSeqCont_full :
    ∃ C : full.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ full.IsSeqCont C :=
  isRCA0Omega_full.modelsExists2_iff_exists_not_isSeqCont.mp modelsExists2_full

/-- The full standard type structure `TypeStructure.full` admits an $\varepsilon$-$\delta$
discontinuous type-$2$ functional. -/
theorem exists_not_isEpsDeltaCont_full :
    ∃ C : full.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ full.IsEpsDeltaCont C :=
  isRCA0Omega_full.modelsExists2_iff_exists_not_isEpsDeltaCont.mp modelsExists2_full

end KohlenbachContinuityEquivalences

end TypeStructure
