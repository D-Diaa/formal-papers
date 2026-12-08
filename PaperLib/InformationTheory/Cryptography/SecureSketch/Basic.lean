module

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Basic
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.Fintype.Pi
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.UniversalHash
public import PaperLib.InformationTheory.Entropy.AverageMinEntropy
public import TauCeti.InformationTheory.Coding.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.LeftoverHash
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Information-Theoretic Secure Sketches and Fuzzy Extractors

This module formalizes the information-theoretic secure-sketch and fuzzy-extractor framework of
Dodis, Ostrovsky, Reyzin, and Smith (2004/2008) over `Cslib.Crypto.SecureSketch` and
`Cslib.Crypto.FuzzyExtractor`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Generalized Leftover Hash Lemma** (`generalizedLeftoverHash_avgMinEntropy`, DORS Lemma 2.4):
  for any $2$-universal hash family `H : S → A → K` and finite joint distribution `joint` on
  `B × A`, the statistical distance between `(H(S, A), B, S)` and `(U_K, B, S)` is at most
  `(1 / 2) * √(|K| * 2^(-H̃_∞(A | B)))`.
* **Code-offset secure sketch** (`codeOffsetSketch`, DORS §3.1): over any finite additive
  commutative group `M` with a nonempty code `C : Finset M` and decoder `dec`, sampling `c ← C`
  uniformly and outputting `w - c` achieves zero-error recovery for any symmetric
  translation-invariant distance (`codeOffsetSketch_correct`) with entropy loss at most
  `log₂ |M| - log₂ |C|` (`codeOffsetSketch_avgMinEntropy_ge`), specializing to
  `(n - k) * log₂ |F|` for a linear code (`codeOffsetSketch_linearCode_avgMinEntropy_ge`).
* **Syndrome secure sketch** (`syndromeSketch`, DORS §3.2): deterministic sketching
  `w ↦ C.mkQ w` for a linear code `C : TauCeti.LinearCode F ι` achieves zero-error Hamming
  recovery (`syndromeSketch_correct`) with entropy loss at most `(n - k) * log₂ |F|`
  (`syndromeSketch_avgMinEntropy_ge`).
* **Sketch-and-extract IT fuzzy extractor** (`itFuzzyExtractor_of_secureSketch`, DORS Theorem 4.1):
  combining any correct secure sketch with a $2$-universal hash family yields a correct fuzzy
  extractor whose real and ideal laws are within `(1 / 2) * √(|Key| * 2^(-m'))` in statistical
  distance, and hence unconditionally `ComputationallySecureFor` against all distinguishers
  (`itFuzzyExtractor_computationallySecureFor`).
* **Sphere-packing entropy-loss lower bound** (`secureSketch_hamming_entropyLoss_ge`): any
  (possibly randomized) zero-error `t`-correct Hamming secure sketch over `ι → F` loses at least
  `log₂ |B_t|` bits of average min-entropy on the uniform source.

Note on argument order: `Cslib.Crypto.SecureSketch.jointSketch ss W : PMF (M × Sketch)` orders
pairs as `(source, sketch)`, whereas `PaperLib.InformationTheory.avgMinEntropy` conditions on the
first coordinate `(conditioning, source)`. Accordingly, `H̃_∞(W | SS(W))` is written
`avgMinEntropy ((ss.jointSketch W).map Prod.swap)`.

## Main definitions

* `genLHLReal`, `genLHLIdeal`: real and ideal distributions for the generalized LHL.
* `codeOffsetSketch`: randomized code-offset secure sketch over an additive commutative group.
* `syndromeSketch`: deterministic syndrome secure sketch for a linear code.
* `sketchHelperEquiv`: canonical equivalence `SketchHelper Sketch Seed ≃ Sketch × Seed`.
* `hammingBall`: closed Hamming ball of radius `t` centered at `w : ι → F`.

## Main results

* `generalizedLeftoverHash_avgMinEntropy`: DORS Lemma 2.4 for average min-entropy.
* `codeOffsetSketch_correct`, `codeOffsetSketch_avgMinEntropy_ge`,
  `codeOffsetSketch_linearCode_avgMinEntropy_ge`: correctness and entropy loss (DORS §3.1).
* `syndromeSketch_correct`, `syndromeSketch_avgMinEntropy_ge`: correctness and entropy loss
  (DORS §3.2).
* `itFuzzyExtractor_of_secureSketch`, `itFuzzyExtractor_computationallySecureFor`:
  sketch-and-extract IT fuzzy extractor and unconditional security (DORS Theorem 4.1).
* `card_hammingBall_eq`, `secureSketch_hamming_entropyLoss_ge`: translation invariance of Hamming
  ball volume and the sphere-packing entropy-loss lower bound.

## References

* Y. Dodis, L. Reyzin, and A. Smith, *Fuzzy Extractors: How to Generate Strong Keys from
  Biometrics and Other Noisy Data*, EUROCRYPT 2004, LNCS 3027, pp. 523–540, 2004.
* Y. Dodis, R. Ostrovsky, L. Reyzin, and A. Smith, *Fuzzy Extractors: How to Generate Strong Keys
  from Biometrics and Other Noisy Data*, SIAM J. Comput. 38(1):97–139, 2008,
  doi:10.1137/060651380.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.SecureSketch

open Cslib Cslib.Crypto Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Generalized Leftover Hash Lemma (DORS Lemma 2.4) -/

section GeneralizedLHL

/-- Real joint distribution `(H(S, A), B, S)` in the generalized leftover hash lemma, where
`(B, A) ~ joint` and `S` is drawn independently and uniformly from `S`. -/
noncomputable def genLHLReal {A B S K : Type*} [Fintype S] [Nonempty S]
    (H : S → A → K) (joint : PMF (B × A)) : PMF (K × B × S) :=
  joint.bind fun (b, a) => (uniformOfFintype S).map fun s => (H s a, b, s)

/-- Ideal joint distribution `(U_K, B, S)` in the generalized leftover hash lemma, where `B` has
the first marginal of `joint`, and `S`, `U_K` are drawn independently and uniformly. -/
noncomputable def genLHLIdeal {A B S K : Type*} [Fintype S] [Nonempty S]
    [Fintype K] [Nonempty K] (joint : PMF (B × A)) : PMF (K × B × S) :=
  (joint.map Prod.fst).bind fun b =>
    (uniformOfFintype S).bind fun s =>
      (uniformOfFintype K).map fun u => (u, b, s)

private theorem fiber_eq_extractorJointPMF {A S K : Type*} [Fintype S] [Nonempty S]
    (H : S → A → K) (p : PMF A) :
    (p.bind fun a => (uniformOfFintype S).map fun s => (H s a, s)) =
      extractorJointPMF (hashExtractor H) p := by
  classical
  ext ⟨k, s⟩
  rw [PMF.bind_apply, extractorJointPMF_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [PMF.map_apply, tsum_eq_single s]
  · simp only [uniformOfFintype_apply, Prod.mk.injEq, and_true, hashExtractor_apply]
    split_ifs <;> simp
  · intro s' hs'
    simp [Ne.symm hs']

private theorem fiber_dist_sq_le {A S K : Type*} [Finite A] [Fintype S] [Nonempty S]
    [Fintype K] [Nonempty K] {H : S → A → K} (hH : IsUniversalHashFamily H) (p : PMF A) :
    dist (p.bind fun a => (uniformOfFintype S).map fun s => (H s a, s))
        (uniformOfFintype (K × S)) ^ 2 ≤
      (1 / 4 : ℝ) * (Fintype.card K : ℝ) * collisionProbability p := by
  let _ := Fintype.ofFinite A
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set q : PMF (K × S) := p.bind fun a => (uniformOfFintype S).map fun s => (H s a, s)
  have hcs := dist_uniform_sq_le q
  have hcol : collisionProbability q ≤
      (1 + ((Fintype.card K : ℝ) - 1) * collisionProbability p) /
        ((Fintype.card S : ℝ) * (Fintype.card K : ℝ)) := by
    have hq_eq : collisionProbability q =
        pmfCollisionProb (extractorJointPMF (hashExtractor H) p) := by
      have hq : q = extractorJointPMF (hashExtractor H) p := fiber_eq_extractorJointPMF H p
      rw [collisionProbability_eq_sum, pmfCollisionProb_def, hq]
    have hp_eq : collisionProbability p = pmfCollisionProb p := by
      rw [collisionProbability_eq_sum, pmfCollisionProb_def]
    rw [hq_eq, hp_eq]
    exact pmfCollisionProb_extractorJointPMF_hashExtractor_le hH p
  have hKS_nonneg : (0 : ℝ) ≤ Fintype.card (K × S) := Nat.cast_nonneg _
  have hmul : (Fintype.card (K × S) : ℝ) * collisionProbability q - 1 ≤
      (Fintype.card K : ℝ) * collisionProbability p := by
    calc (Fintype.card (K × S) : ℝ) * collisionProbability q - 1
        ≤ (Fintype.card (K × S) : ℝ) *
            ((1 + ((Fintype.card K : ℝ) - 1) * collisionProbability p) /
              ((Fintype.card S : ℝ) * (Fintype.card K : ℝ))) - 1 := by
          linarith [mul_le_mul_of_nonneg_left hcol hKS_nonneg]
      _ = ((Fintype.card K : ℝ) - 1) * collisionProbability p := by
          rw [Fintype.card_prod, Nat.cast_mul]
          field_simp
          ring
      _ ≤ (Fintype.card K : ℝ) * collisionProbability p := by
          nlinarith [collisionProbability_nonneg p]
  linarith

/-- **Generalized Leftover Hash Lemma** for average min-entropy (Dodis–Ostrovsky–Reyzin–Smith,
Lemma 2.4): for any $2$-universal hash family `H : S → A → K` and joint distribution
`joint : PMF (B × A)`,
`dist (H(S, A), B, S) (U_K, B, S) ≤ (1 / 2) * √(|K| * 2^(-H̃_∞(A | B)))`. -/
theorem generalizedLeftoverHash_avgMinEntropy {A B S K : Type*}
    [Finite A] [Fintype B] [Fintype S] [Nonempty S] [Fintype K] [Nonempty K]
    (H : S → A → K) (hH : IsUniversalHashFamily H) (joint : PMF (B × A)) :
    dist (genLHLReal H joint) (genLHLIdeal joint) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * (2 : ℝ) ^ (-avgMinEntropy joint)) := by
  let _ := Fintype.ofFinite A
  let reord : B × K × S → K × B × S := fun p => (p.2.1, p.1, p.2.2)
  let f : B → PMF (K × S) := fun b =>
    (conditionalSnd joint b).bind fun a => (uniformOfFintype S).map fun s => (H s a, s)
  let g : B → PMF (K × S) := fun _ => uniformOfFintype (K × S)
  have hreal : ((joint.map Prod.fst).bind fun b => (f b).map (b, ·)).map reord =
      genLHLReal H joint := by
    rw [genLHLReal]
    conv_rhs => rw [← bind_conditionalSnd joint]
    simp only [f, reord, PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map,
      Function.comp_def]
  have hunif : uniformOfFintype (K × S) =
      (uniformOfFintype S).bind fun s => (uniformOfFintype K).map fun u => (u, s) := by
    classical
    ext ⟨k, s⟩
    rw [uniformOfFintype_apply, PMF.bind_apply, tsum_eq_single s]
    · rw [uniformOfFintype_apply, PMF.map_apply, tsum_eq_single k]
      · simp only [uniformOfFintype_apply, ↓reduceIte, Fintype.card_prod, Nat.cast_mul]
        rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
          mul_comm]
      · intro k' hk'
        simp [Ne.symm hk']
    · intro s' hs'
      have h0 : ((uniformOfFintype K).map fun u => (u, s')) (k, s) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro u
        simp [Ne.symm hs']
      simp [h0]
  have hideal : ((joint.map Prod.fst).bind fun b => (g b).map (b, ·)).map reord =
      genLHLIdeal joint := by
    rw [genLHLIdeal]
    simp only [g, hunif, reord, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsq : dist (genLHLReal H joint) (genLHLIdeal joint) ^ 2 ≤
      (1 / 4 : ℝ) * (Fintype.card K : ℝ) * (2 : ℝ) ^ (-avgMinEntropy joint) := by
    calc dist (genLHLReal H joint) (genLHLIdeal joint) ^ 2
        = dist (((joint.map Prod.fst).bind fun b => (f b).map (b, ·)).map reord)
            (((joint.map Prod.fst).bind fun b => (g b).map (b, ·)).map reord) ^ 2 := by
          rw [hreal, hideal]
      _ ≤ dist ((joint.map Prod.fst).bind fun b => (f b).map (b, ·))
            ((joint.map Prod.fst).bind fun b => (g b).map (b, ·)) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (dist_map_le _ _ reord) 2
      _ ≤ ∑ b : B, ((joint.map Prod.fst) b).toReal * dist (f b) (g b) ^ 2 :=
          dist_bind_pair_sq_le (joint.map Prod.fst) f g
      _ ≤ ∑ b : B, ((joint.map Prod.fst) b).toReal *
            ((1 / 4 : ℝ) * (Fintype.card K : ℝ) *
              collisionProbability (conditionalSnd joint b)) :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (fiber_dist_sq_le hH (conditionalSnd joint b))
              ENNReal.toReal_nonneg
      _ = (1 / 4 : ℝ) * (Fintype.card K : ℝ) *
            ∑ b : B, ((joint.map Prod.fst) b).toReal *
              collisionProbability (conditionalSnd joint b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ (1 / 4 : ℝ) * (Fintype.card K : ℝ) * (2 : ℝ) ^ (-avgMinEntropy joint) :=
          mul_le_mul_of_nonneg_left
            (expected_collisionProbability_le_rpow_neg_avgMinEntropy joint) (by positivity)
  have h2 : 2 * dist (genLHLReal H joint) (genLHLIdeal joint) ≤
      Real.sqrt ((Fintype.card K : ℝ) * (2 : ℝ) ^ (-avgMinEntropy joint)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  linarith

end GeneralizedLHL

/-! ### Code-Offset Secure Sketch (DORS §3.1) -/

section CodeOffset

/-- The code-offset secure sketch (Dodis–Ostrovsky–Reyzin–Smith, §3.1) over an additive
commutative group `M`, using a nonempty finite code `C : Finset M` and decoder `dec : M → M`:
* `sketch w` draws `c ← C` uniformly and outputs `w - c`;
* `recover w' s` returns `dec (w' - s) + s`. -/
noncomputable def codeOffsetSketch {M : Type} [AddCommGroup M]
    (C : Finset M) (hC : C.Nonempty) (dec : M → M) : Cslib.Crypto.SecureSketch M M where
  sketch w :=
    let _ : Nonempty ↥C := hC.coe_sort
    do
      let c ← ProbComp.uniform ↥C
      return w - c.1
  recover w' s := pure (dec (w' - s) + s)

/-- Zero-error recovery correctness of the code-offset secure sketch (DORS §3.1): if `dis` is
symmetric and translation-invariant and `dec` corrects every error `e` with `dis e 0 ≤ t` on all
codewords `c ∈ C`, then `codeOffsetSketch C hC dec` is `t`-correct with respect to `dis`. -/
theorem codeOffsetSketch_correct {M : Type} [AddCommGroup M]
    (C : Finset M) (hC : C.Nonempty) (dec : M → M)
    (dis : M → M → ℕ) (t : ℕ)
    (h_symm : ∀ x y, dis x y = dis y x)
    (h_trans : ∀ x y z, dis (x + z) (y + z) = dis x y)
    (h_dec : ∀ c ∈ C, ∀ e, dis e 0 ≤ t → dec (c + e) = c) :
    (codeOffsetSketch C hC dec).Correct dis t := by
  have : Nonempty ↥C := hC.coe_sort
  intro w w' hdis s hs wHat hwHat
  change s ∈ (ProbComp.eval (do
    let c ← ProbComp.uniform ↥C
    return w - c.1)).support at hs
  change wHat ∈ (ProbComp.eval (pure (dec (w' - s) + s))).support at hwHat
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, mem_support_uniformOfFintype,
    true_and] at hs hwHat
  obtain ⟨c, rfl⟩ := hs
  subst hwHat
  have herr : dis (w' - w) 0 ≤ t := by
    have h1 : dis (w' - w) 0 = dis w' w := by
      rw [← h_trans (w' - w) 0 w, sub_add_cancel, zero_add]
    rw [h1, h_symm]
    exact hdis
  have hshift : w' - (w - c.1) = c.1 + (w' - w) := by abel
  rw [hshift, h_dec c.1 c.2 (w' - w) herr]
  abel

private theorem jointSketch_swap_apply {M Sketch : Type}
    (ss : Cslib.Crypto.SecureSketch M Sketch) (W : PMF M) (s : Sketch) (w : M) :
    ((ss.jointSketch W).map Prod.swap) (s, w) = W w * ProbComp.eval (ss.sketch w) s := by
  classical
  rw [PMF.map_apply, tsum_eq_single (w, s)]
  · simp only [Prod.swap_prod_mk, ↓reduceIte, Cslib.Crypto.SecureSketch.jointSketch]
    change (W.bind fun w' => (ProbComp.eval (ss.sketch w')).bind fun s' => PMF.pure (w', s'))
      (w, s) = _
    rw [PMF.bind_apply, tsum_eq_single w]
    · congr 1
      rw [PMF.bind_apply, tsum_eq_single s]
      · simp
      · intro s' hs'
        simp [PMF.pure_apply, Ne.symm hs']
    · intro w' hw'
      have h0 : ((ProbComp.eval (ss.sketch w')).bind fun s' => PMF.pure (w', s')) (w, s) = 0 := by
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro s'
        simp [PMF.pure_apply, Ne.symm hw']
      rw [h0, mul_zero]
  · intro ⟨w', s'⟩ hne
    simp only [Prod.swap_prod_mk, Prod.mk.injEq]
    split_ifs with h
    · exact absurd (Prod.ext h.2.symm h.1.symm) hne
    · rfl

/-- Average min-entropy lower bound for the code-offset secure sketch (DORS §3.1): for any source
`W : PMF M` and any nonempty finite code `C : Finset M`, the entropy loss is at most
`log₂ |M| - log₂ |C|`. -/
theorem codeOffsetSketch_avgMinEntropy_ge {M : Type} [AddCommGroup M] [Fintype M]
    (C : Finset M) (hC : C.Nonempty) (dec : M → M) (W : PMF M) :
    minEntropy W - (Real.logb 2 (Fintype.card M) - Real.logb 2 C.card) ≤
      avgMinEntropy (((codeOffsetSketch C hC dec).jointSketch W).map Prod.swap) := by
  classical
  have : Nonempty ↥C := hC.coe_sort
  set ss := codeOffsetSketch C hC dec
  set J : PMF (M × M) := (ss.jointSketch W).map Prod.swap
  have hM_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hsketch_le : ∀ w s : M, (ProbComp.eval (ss.sketch w) s).toReal ≤ (C.card : ℝ)⁻¹ := by
    intro w s
    have heval : ProbComp.eval (ss.sketch w) s =
        ∑' c : ↥C, if s = w - c.1 then (C.card : ℝ≥0∞)⁻¹ else 0 := by
      change (ProbComp.eval (do
        let c ← ProbComp.uniform ↥C
        return w - c.1)) s = _
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_apply,
        uniformOfFintype_apply, PMF.pure_apply, Fintype.card_coe, mul_ite, mul_one, mul_zero]
    have hle_enn : ProbComp.eval (ss.sketch w) s ≤ (C.card : ℝ≥0∞)⁻¹ := by
      rw [heval]
      by_cases hmem : w - s ∈ C
      · rw [tsum_eq_single ⟨w - s, hmem⟩]
        · simp [sub_sub_cancel]
        · intro c hc
          split_ifs with hs
          · exfalso
            apply hc
            ext
            dsimp only
            rw [hs, sub_sub_cancel]
          · rfl
      · rw [tsum_eq_zero_iff.mpr]
        · exact bot_le
        · intro c
          split_ifs with hs
          · exfalso
            exact hmem (by rw [hs, sub_sub_cancel]; exact c.2)
          · rfl
    have hne_top : (C.card : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp [hC.card_pos.ne']
    calc (ProbComp.eval (ss.sketch w) s).toReal
        ≤ ((C.card : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_mono hne_top hle_enn
      _ = (C.card : ℝ)⁻¹ := by simp
  have hpt : ∀ s w : M, (J (s, w)).toReal ≤ (2 : ℝ) ^ (-minEntropy W) * (C.card : ℝ)⁻¹ := by
    intro s w
    change (((ss.jointSketch W).map Prod.swap) (s, w)).toReal ≤ _
    rw [jointSketch_swap_apply, ENNReal.toReal_mul]
    exact mul_le_mul (toReal_apply_le_rpow_neg_minEntropy W w) (hsketch_le w s)
      ENNReal.toReal_nonneg (by positivity)
  have hbound : (2 : ℝ) ^ (-avgMinEntropy J) ≤
      (Fintype.card M : ℝ) * ((2 : ℝ) ^ (-minEntropy W) * (C.card : ℝ)⁻¹) := by
    rw [rpow_neg_avgMinEntropy_eq_sum_sup'_joint]
    calc ∑ s : M, Finset.univ.sup' Finset.univ_nonempty (fun w => (J (s, w)).toReal)
        ≤ ∑ _s : M, (2 : ℝ) ^ (-minEntropy W) * (C.card : ℝ)⁻¹ :=
          Finset.sum_le_sum fun s _ => Finset.sup'_le _ _ fun w _ => hpt s w
      _ = (Fintype.card M : ℝ) * ((2 : ℝ) ^ (-minEntropy W) * (C.card : ℝ)⁻¹) := by simp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hbound
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_mul hM_pos.ne' (by positivity),
    Real.logb_mul (by positivity) (inv_ne_zero hC_pos.ne'),
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_inv] at hlog
  linarith

/-- Specialization of `codeOffsetSketch_avgMinEntropy_ge` to a linear code
`C : TauCeti.LinearCode F ι`: the entropy loss is at most `(n - k) * log₂ |F|`, where
`n = Fintype.card ι` and `k = Module.finrank F C`. -/
theorem codeOffsetSketch_linearCode_avgMinEntropy_ge
    {F ι : Type} [Field F] [Fintype F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (Cfin : Finset (ι → F)) (hCfin : ∀ x, x ∈ Cfin ↔ x ∈ C)
    (hC : Cfin.Nonempty) (dec : (ι → F) → (ι → F)) (W : PMF (ι → F)) :
    minEntropy W -
        ((Fintype.card ι - Module.finrank F C : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) ≤
      avgMinEntropy (((codeOffsetSketch Cfin hC dec).jointSketch W).map Prod.swap) := by
  classical
  have hrank_le : Module.finrank F C ≤ Fintype.card ι := by
    calc Module.finrank F C ≤ Module.finrank F (ι → F) := Submodule.finrank_le C
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card F
  have hcardC : Cfin.card = Fintype.card F ^ Module.finrank F C := by
    have hbij : Cfin.card = Fintype.card C := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.1, (hCfin x.1).mp x.2⟩
          invFun := fun x => ⟨x.1, (hCfin x.1).mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hbij, Module.card_eq_pow_finrank (K := F) (V := C)]
  have hlogM : Real.logb 2 (Fintype.card (ι → F) : ℝ) =
      (Fintype.card ι : ℝ) * Real.logb 2 (Fintype.card F) := by
    rw [Fintype.card_fun, Nat.cast_pow, Real.logb_pow]
  have hlogC : Real.logb 2 (Cfin.card : ℝ) =
      (Module.finrank F C : ℝ) * Real.logb 2 (Fintype.card F) := by
    rw [hcardC, Nat.cast_pow, Real.logb_pow]
  have hloss : Real.logb 2 (Fintype.card (ι → F) : ℝ) - Real.logb 2 (Cfin.card : ℝ) =
      ((Fintype.card ι - Module.finrank F C : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
    rw [hlogM, hlogC, Nat.cast_sub hrank_le]
    ring
  have hge := codeOffsetSketch_avgMinEntropy_ge Cfin hC dec W
  linarith [hloss]

end CodeOffset

/-! ### Syndrome Secure Sketch (DORS §3.2) -/

section Syndrome

/-- The syndrome secure sketch (Dodis–Ostrovsky–Reyzin–Smith, §3.2) for a linear code
`C : TauCeti.LinearCode F ι` and syndrome decoder `synDec : ((ι → F) ⧸ C) → (ι → F)`:
* `sketch w` deterministically outputs the coset syndrome `C.mkQ w`;
* `recover w' s` returns `w' - synDec (C.mkQ w' - s)`. -/
def syndromeSketch {F ι : Type} [Field F]
    (C : TauCeti.LinearCode F ι) (synDec : ((ι → F) ⧸ C) → (ι → F)) :
    Cslib.Crypto.SecureSketch (ι → F) ((ι → F) ⧸ C) where
  sketch w := pure (C.mkQ w)
  recover w' s := pure (w' - synDec (C.mkQ w' - s))

/-- Zero-error Hamming recovery correctness of the syndrome secure sketch (DORS §3.2): if
`synDec (C.mkQ e) = e` for every error vector `e` of Hamming weight at most `t`, then
`syndromeSketch C synDec` is `t`-correct with respect to `hammingDist`. -/
theorem syndromeSketch_correct {F ι : Type} [Field F] [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (synDec : ((ι → F) ⧸ C) → (ι → F)) (t : ℕ)
    (h_dec : ∀ e : ι → F, hammingNorm e ≤ t → synDec (C.mkQ e) = e) :
    (syndromeSketch C synDec).Correct hammingDist t := by
  intro w w' hdis s hs wHat hwHat
  change s ∈ (ProbComp.eval (pure (C.mkQ w))).support at hs
  change wHat ∈ (ProbComp.eval (pure (w' - synDec (C.mkQ w' - s)))).support at hwHat
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs hwHat
  subst hs hwHat
  have herr : hammingNorm (w' - w) ≤ t := by
    have hnorm : hammingNorm (w' - w) = hammingDist w w' := by
      rw [sub_eq_neg_add, ← hammingDist_eq_hammingNorm w w']
    rwa [hnorm]
  rw [← map_sub, h_dec (w' - w) herr, sub_sub_cancel]

/-- Average min-entropy lower bound for the syndrome secure sketch (DORS §3.2): for any source
`W : PMF (ι → F)`, the entropy loss is at most `(n - k) * log₂ |F|`, where `n = Fintype.card ι`
and `k = Module.finrank F C`. -/
theorem syndromeSketch_avgMinEntropy_ge {F ι : Type} [Field F] [Fintype F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (synDec : ((ι → F) ⧸ C) → (ι → F)) (W : PMF (ι → F)) :
    minEntropy W -
        ((Fintype.card ι - Module.finrank F C : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) ≤
      open scoped Classical in
      avgMinEntropy (((syndromeSketch C synDec).jointSketch W).map Prod.swap) := by
  classical
  let _ := Fintype.ofFinite ((ι → F) ⧸ C)
  set J : PMF (((ι → F) ⧸ C) × (ι → F)) :=
    ((syndromeSketch C synDec).jointSketch W).map Prod.swap
  set J' : PMF ((((ι → F) ⧸ C) × Unit) × (ι → F)) := J.map (Prod.map (·, ()) id)
  have hJ'_eq : avgMinEntropy J' = avgMinEntropy J :=
    avgMinEntropy_map_fst_of_injective J fun _ _ h => (Prod.mk.inj h).1
  have hdors := avgMinEntropy_dors_ge J'
  have hJ_map : J = W.map fun w => (C.mkQ w, w) := by
    simp only [J, Cslib.Crypto.SecureSketch.jointSketch, syndromeSketch, pmf_norm]
    rfl
  have hpair_ge : minEntropy W ≤
      avgMinEntropy (J'.map fun t => (t.1.2, (t.1.1, t.2))) := by
    have h1 := avgMinEntropy_fst_le_pair (J.map ((), ·))
    have hlhs : (J.map ((), ·)).map (fun t => (t.1, t.2.2)) = W.map ((), ·) := by
      rw [hJ_map, PMF.map_comp, PMF.map_comp]
      rfl
    have hrhs : (J.map ((), ·)).map (fun t => (t.1, (t.2.1, t.2.2))) =
        J'.map (fun t => (t.1.2, (t.1.1, t.2))) := by
      simp only [J', PMF.map_comp]
      rfl
    rw [hlhs, hrhs, avgMinEntropy_map_const] at h1
    exact h1
  have hrank : Module.finrank F ((ι → F) ⧸ C) = Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_quotient_add_finrank C
    rw [Module.finrank_fintype_fun_eq_card F] at hsum
    omega
  have hcard : Fintype.card ((ι → F) ⧸ C) =
      Fintype.card F ^ (Fintype.card ι - Module.finrank F C) := by
    rw [← hrank, Module.card_eq_pow_finrank (K := F) (V := (ι → F) ⧸ C)]
  have hlog : Real.logb 2 (Fintype.card ((ι → F) ⧸ C) : ℝ) =
      ((Fintype.card ι - Module.finrank F C : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
    rw [hcard, Nat.cast_pow, Real.logb_pow]
  rw [hJ'_eq, hlog] at hdors
  linarith

end Syndrome

/-! ### Sketch-and-Extract IT Fuzzy Extractor (DORS Theorem 4.1) -/

section FuzzyExtractor

/-- Canonical equivalence between `SketchHelper Sketch Seed` and `Sketch × Seed`. -/
def sketchHelperEquiv (Sketch Seed : Type) : SketchHelper Sketch Seed ≃ Sketch × Seed where
  toFun p := (p.sketch, p.seed)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem dist_sketchAndExtract_le
    {M Sketch Seed Key : Type}
    [Finite M] [Finite Sketch] [Fintype Seed] [Nonempty Seed]
    [Fintype Key] [Nonempty Key]
    [Fintype (SketchHelper Sketch Seed)]
    (ss : Cslib.Crypto.SecureSketch M Sketch)
    (H : Seed → M → Key) (hH : IsUniversalHashFamily H)
    (W : PMF M) {m' : ℝ}
    (hm' : m' ≤ avgMinEntropy ((ss.jointSketch W).map Prod.swap)) :
    let fe := ss.sketchAndExtract (fun w s => H s w)
    dist (fe.realDistribution W) (fe.idealDistribution W) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * (2 : ℝ) ^ (-m')) := by
  let _ := Fintype.ofFinite Sketch
  intro fe
  let pack : Key × Sketch × Seed → Key × SketchHelper Sketch Seed :=
    fun t => (t.1, ⟨t.2.1, t.2.2⟩)
  have hreal : (genLHLReal H ((ss.jointSketch W).map Prod.swap)).map pack =
      fe.realDistribution W := by
    rw [Cslib.Crypto.SecureSketch.realDistribution_sketchAndExtract]
    simp only [genLHLReal, Cslib.Crypto.SecureSketch.extractorRealLaw, pack, pmf_norm]
    rfl
  have hideal : (genLHLIdeal ((ss.jointSketch W).map Prod.swap)).map pack =
      fe.idealDistribution W := by
    rw [Cslib.Crypto.SecureSketch.idealDistribution_sketchAndExtract]
    simp only [genLHLIdeal, Cslib.Crypto.SecureSketch.extractorIdealLaw, pack, pmf_norm]
    rfl
  have hlhl := generalizedLeftoverHash_avgMinEntropy H hH ((ss.jointSketch W).map Prod.swap)
  have hrpow : (2 : ℝ) ^ (-avgMinEntropy ((ss.jointSketch W).map Prod.swap)) ≤
      (2 : ℝ) ^ (-m') :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hm')
  calc dist (fe.realDistribution W) (fe.idealDistribution W)
      = dist ((genLHLReal H ((ss.jointSketch W).map Prod.swap)).map pack)
          ((genLHLIdeal ((ss.jointSketch W).map Prod.swap)).map pack) := by
        rw [hreal, hideal]
    _ ≤ dist (genLHLReal H ((ss.jointSketch W).map Prod.swap))
          (genLHLIdeal ((ss.jointSketch W).map Prod.swap)) :=
        dist_map_le _ _ pack
    _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) *
          (2 : ℝ) ^ (-avgMinEntropy ((ss.jointSketch W).map Prod.swap))) := hlhl
    _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * (2 : ℝ) ^ (-m')) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)))
          (by norm_num)

/-- **Sketch-and-extract information-theoretic fuzzy extractor** (DORS Theorem 4.1): combining a
zero-error `t`-correct secure sketch `ss` with a $2$-universal hash family `H` produces a fuzzy
extractor that is zero-error `t`-correct and whose real `(R, P)` and ideal `(U, P)` distributions
have statistical distance at most `(1 / 2) * √(|Key| * 2^(-m'))` on any source `W` with residual
average min-entropy `H̃_∞(W | SS(W)) ≥ m'`. -/
theorem itFuzzyExtractor_of_secureSketch
    {M Sketch Seed Key : Type}
    [Finite M] [Finite Sketch] [Fintype Seed] [Nonempty Seed]
    [Fintype Key] [Nonempty Key]
    [Fintype (SketchHelper Sketch Seed)]
    (ss : Cslib.Crypto.SecureSketch M Sketch) {dis : M → M → ℕ} {t : ℕ}
    (hcorr : ss.Correct dis t)
    (H : Seed → M → Key) (hH : IsUniversalHashFamily H)
    (W : PMF M) {m' : ℝ}
    (hm' : m' ≤ avgMinEntropy ((ss.jointSketch W).map Prod.swap)) :
    let fe := ss.sketchAndExtract (fun w s => H s w)
    fe.Correct dis t ∧
      dist (fe.realDistribution W) (fe.idealDistribution W) ≤
        (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * (2 : ℝ) ^ (-m')) :=
  ⟨hcorr.sketchAndExtract (fun w s => H s w), dist_sketchAndExtract_le ss H hH W hm'⟩

private theorem game_advantage_le_dist (g₁ g₂ : Game) :
    (Game.advantage g₁ g₂ : ℝ) ≤ dist g₁ g₂ := by
  have h1 : (g₁ true).toReal + (g₁ false).toReal = 1 := by
    simpa [Fintype.sum_bool] using sum_toReal g₁
  have h2 : (g₂ true).toReal + (g₂ false).toReal = 1 := by
    simpa [Fintype.sum_bool] using sum_toReal g₂
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    dist_eq, Fintype.sum_bool]
  have hfalse : |(g₁ false).toReal - (g₂ false).toReal| =
      |(g₁ true).toReal - (g₂ true).toReal| := by
    rw [show (g₁ false).toReal - (g₂ false).toReal =
      -((g₁ true).toReal - (g₂ true).toReal) by linarith, abs_neg]
  linarith

/-- Unconditional security corollary of `itFuzzyExtractor_of_secureSketch`: against *all*
(computationally unbounded) distinguishers, the sketch-and-extract fuzzy extractor satisfies
`ComputationallySecureFor` with advantage bound `ε` on the family of sources with residual average
min-entropy at least `m'`, whenever `(1 / 2) * √(|Key| * 2^(-m')) ≤ ε`. -/
theorem itFuzzyExtractor_computationallySecureFor
    {M Sketch Seed Key : Type}
    [Finite M] [Finite Sketch] [Fintype Seed] [Nonempty Seed]
    [Fintype Key] [Nonempty Key]
    (ss : Cslib.Crypto.SecureSketch M Sketch)
    (H : Seed → M → Key) (hH : IsUniversalHashFamily H)
    {m' : ℝ} {ε : ℝ≥0}
    (hε : (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * (2 : ℝ) ^ (-m')) ≤ ε) :
    (ss.sketchAndExtract (fun w s => H s w)).ComputationallySecureFor
      {W | m' ≤ avgMinEntropy ((ss.jointSketch W).map Prod.swap)} (fun _ => True) ε := by
  let _ := Fintype.ofFinite Sketch
  let _ : Fintype (SketchHelper Sketch Seed) :=
    Fintype.ofEquiv (Sketch × Seed) (sketchHelperEquiv Sketch Seed).symm
  intro W hm' D _
  rw [← NNReal.coe_le_coe]
  simp only [Cslib.Crypto.FuzzyExtractor.securityAdvantage,
    Cslib.Crypto.FuzzyExtractor.realGame_eq_bind,
    Cslib.Crypto.FuzzyExtractor.idealGame_eq_bind]
  calc (Game.advantage
          (((ss.sketchAndExtract fun w s => H s w).realDistribution W).bind
            fun rp => ProbComp.eval (D rp.1 rp.2))
          (((ss.sketchAndExtract fun w s => H s w).idealDistribution W).bind
            fun up => ProbComp.eval (D up.1 up.2)) : ℝ)
      ≤ dist (((ss.sketchAndExtract fun w s => H s w).realDistribution W).bind
            fun rp => ProbComp.eval (D rp.1 rp.2))
          (((ss.sketchAndExtract fun w s => H s w).idealDistribution W).bind
            fun up => ProbComp.eval (D up.1 up.2)) := game_advantage_le_dist _ _
    _ ≤ dist ((ss.sketchAndExtract fun w s => H s w).realDistribution W)
          ((ss.sketchAndExtract fun w s => H s w).idealDistribution W) :=
        dist_bind_le _ _ _
    _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * (2 : ℝ) ^ (-m')) :=
        dist_sketchAndExtract_le ss H hH W hm'
    _ ≤ ε := hε

end FuzzyExtractor

/-! ### Sphere-Packing Entropy-Loss Lower Bound -/

section SpherePacking

/-- Closed Hamming ball of radius `t` centered at `w : ι → F`. -/
def hammingBall (ι F : Type*) [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    (t : ℕ) (w : ι → F) : Finset (ι → F) :=
  Finset.univ.filter fun w' => hammingDist w w' ≤ t

/-- Membership characterization for `hammingBall`. -/
theorem mem_hammingBall_iff {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    {t : ℕ} {w w' : ι → F} :
    w' ∈ hammingBall ι F t w ↔ hammingDist w w' ≤ t := by
  simp [hammingBall]

/-- Every word lies in its own Hamming ball. -/
theorem self_mem_hammingBall {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    (t : ℕ) (w : ι → F) :
    w ∈ hammingBall ι F t w := by
  simp [hammingBall]

/-- Every Hamming ball has cardinality independent of its center. -/
theorem card_hammingBall_eq {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    (t : ℕ) (w₁ w₂ : ι → F) :
    (hammingBall ι F t w₁).card = (hammingBall ι F t w₂).card := by
  let flip : (ι → F) → (ι → F) := fun x i => Equiv.swap (w₁ i) (w₂ i) (x i)
  have hinv : Function.Involutive flip := fun x => funext fun i => Equiv.swap_apply_self _ _ _
  have hdist : ∀ x, hammingDist w₂ (flip x) = hammingDist w₁ x := by
    intro x
    simp only [hammingDist, flip]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    constructor
    · intro h heq
      apply h
      rw [heq, Equiv.swap_apply_left]
    · intro h heq
      apply h
      have := congrArg (Equiv.swap (w₁ i) (w₂ i)) heq
      simpa only [Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_self] using this
  refine Finset.card_bij (fun x _ => flip x)
    (fun x hx => mem_hammingBall_iff.mpr ((hdist x).symm ▸ mem_hammingBall_iff.mp hx))
    (fun _ _ _ _ h => hinv.injective h)
    (fun y hy => ⟨flip y, mem_hammingBall_iff.mpr ?_, hinv y⟩)
  have h' := hdist (flip y)
  rw [hinv y] at h'
  exact h' ▸ mem_hammingBall_iff.mp hy

/-- Every Hamming ball has positive cardinality. -/
theorem card_hammingBall_pos {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    (t : ℕ) (w : ι → F) :
    0 < (hammingBall ι F t w).card :=
  Finset.card_pos.mpr ⟨w, self_mem_hammingBall t w⟩

/-- **Sphere-packing entropy-loss lower bound**: any (possibly randomized) zero-error `t`-correct
Hamming secure sketch over `ι → F` incurs average min-entropy loss at least `log₂ |B_t|` on the
uniform source `W = uniformOfFintype (ι → F)`. -/
theorem secureSketch_hamming_entropyLoss_ge
    {ι F Sketch : Type} [Fintype ι] [DecidableEq ι] [Fintype F] [Nonempty F] [DecidableEq F]
    [Finite Sketch]
    (ss : Cslib.Crypto.SecureSketch (ι → F) Sketch) {t : ℕ}
    (hcorr : ss.Correct hammingDist t) :
    let W := uniformOfFintype (ι → F)
    Real.logb 2 ((hammingBall ι F t (fun _ => Classical.arbitrary F)).card : ℝ) ≤
      minEntropy W - avgMinEntropy ((ss.jointSketch W).map Prod.swap) := by
  classical
  let _ := Fintype.ofFinite Sketch
  intro W
  set w₀ : ι → F := fun _ => Classical.arbitrary F
  set V : ℕ := (hammingBall ι F t w₀).card
  set J : PMF (Sketch × (ι → F)) := (ss.jointSketch W).map Prod.swap
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr (card_hammingBall_pos t w₀)
  have hM_pos : (0 : ℝ) < Fintype.card (ι → F) := Nat.cast_pos.mpr Fintype.card_pos
  have hrow : ∀ s : Sketch,
      ((J.map Prod.fst) s).toReal * (V : ℝ) / (Fintype.card (ι → F) : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun w => (J (s, w)).toReal) := by
    intro s
    let As : Finset (ι → F) :=
      Finset.univ.filter fun w => s ∈ (ProbComp.eval (ss.sketch w)).support
    have hdisj : Set.PairwiseDisjoint (As : Set (ι → F)) (hammingBall ι F t) := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.mem_coe] at hw₁ hw₂
      have hs₁ := (Finset.mem_filter.mp hw₁).2
      have hs₂ := (Finset.mem_filter.mp hw₂).2
      refine Finset.disjoint_left.mpr fun w' h₁ h₂ => hne ?_
      obtain ⟨wHat, hwHat⟩ := (ProbComp.eval (ss.recover w' s)).support_nonempty
      have heq₁ := hcorr w₁ w' (mem_hammingBall_iff.mp h₁) s hs₁ wHat hwHat
      have heq₂ := hcorr w₂ w' (mem_hammingBall_iff.mp h₂) s hs₂ wHat hwHat
      exact heq₁.symm.trans heq₂
    have hpack : As.card * V ≤ Fintype.card (ι → F) := by
      calc As.card * V
          = ∑ _w ∈ As, V := by simp
        _ = ∑ w ∈ As, (hammingBall ι F t w).card :=
            Finset.sum_congr rfl fun w _ => (card_hammingBall_eq t w w₀).symm
        _ = (As.biUnion (hammingBall ι F t)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (ι → F)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (ι → F) := Finset.card_univ
    have hpackR : (As.card : ℝ) * (V : ℝ) ≤ Fintype.card (ι → F) := by exact_mod_cast hpack
    set μs : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun w => (J (s, w)).toReal)
    have hμs_nonneg : 0 ≤ μs :=
      ENNReal.toReal_nonneg.trans
        (Finset.le_sup' (fun w => (J (s, w)).toReal) (Finset.mem_univ w₀))
    have hmarg_eq : ((J.map Prod.fst) s).toReal = ∑ w ∈ As, (J (s, w)).toReal := by
      rw [map_fst_apply, tsum_fintype,
        ENNReal.toReal_sum fun w _ => PMF.apply_ne_top J (s, w)]
      symm
      refine Finset.sum_subset (Finset.subset_univ As) fun w _ hw => ?_
      have hnot : s ∉ (ProbComp.eval (ss.sketch w)).support := by
        intro hmem
        exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmem⟩)
      have hz : ProbComp.eval (ss.sketch w) s = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hnot
      change (((ss.jointSketch W).map Prod.swap) (s, w)).toReal = 0
      rw [jointSketch_swap_apply, hz, mul_zero, ENNReal.toReal_zero]
    have hmarg_le : ((J.map Prod.fst) s).toReal ≤ (As.card : ℝ) * μs := by
      rw [hmarg_eq]
      calc ∑ w ∈ As, (J (s, w)).toReal
          ≤ ∑ _w ∈ As, μs :=
            Finset.sum_le_sum fun w _ =>
              Finset.le_sup' (fun x => (J (s, x)).toReal) (Finset.mem_univ w)
        _ = (As.card : ℝ) * μs := by simp
    refine (div_le_iff₀ hM_pos).mpr ?_
    calc ((J.map Prod.fst) s).toReal * (V : ℝ)
        ≤ ((As.card : ℝ) * μs) * (V : ℝ) := mul_le_mul_of_nonneg_right hmarg_le hV_pos.le
      _ = ((As.card : ℝ) * (V : ℝ)) * μs := by ring
      _ ≤ (Fintype.card (ι → F) : ℝ) * μs := mul_le_mul_of_nonneg_right hpackR hμs_nonneg
      _ = μs * (Fintype.card (ι → F) : ℝ) := by ring
  have hsum_le : (V : ℝ) / (Fintype.card (ι → F) : ℝ) ≤ (2 : ℝ) ^ (-avgMinEntropy J) := by
    rw [rpow_neg_avgMinEntropy_eq_sum_sup'_joint]
    calc (V : ℝ) / (Fintype.card (ι → F) : ℝ)
        = (∑ s : Sketch, ((J.map Prod.fst) s).toReal) * (V : ℝ) / (Fintype.card (ι → F) : ℝ) := by
          rw [sum_toReal, one_mul]
      _ = ∑ s : Sketch, ((J.map Prod.fst) s).toReal * (V : ℝ) / (Fintype.card (ι → F) : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ ∑ s : Sketch, Finset.univ.sup' Finset.univ_nonempty (fun w => (J (s, w)).toReal) :=
          Finset.sum_le_sum fun s _ => hrow s
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hV_pos hM_pos) hsum_le
  rw [Real.logb_div hV_pos.ne' hM_pos.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hminW : minEntropy W = Real.logb 2 (Fintype.card (ι → F) : ℝ) := minEntropy_uniformOfFintype
  linarith

end SpherePacking

/-! ### Non-Vacuity and Sharpness Witnesses: `[3, 1, 3]_2` Repetition Code -/

section RepetitionCodeWitness

private def allOnes3 : Fin 3 → ZMod 2 := fun _ => 1

private def repCode3 : TauCeti.LinearCode (ZMod 2) (Fin 3) :=
  Submodule.span (ZMod 2) {allOnes3}

private def repCode3Fin : Finset (Fin 3 → ZMod 2) := {0, allOnes3}

private lemma repCode3Fin_nonempty : repCode3Fin.Nonempty := ⟨0, by simp [repCode3Fin]⟩

private lemma mem_repCode3Fin_iff (x : Fin 3 → ZMod 2) : x ∈ repCode3Fin ↔ x ∈ repCode3 := by
  simp only [repCode3Fin, repCode3, Finset.mem_insert, Finset.mem_singleton,
    Submodule.mem_span_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩
  · rintro ⟨a, rfl⟩
    fin_cases a
    · left; exact zero_smul _ _
    · right; exact one_smul _ _

private lemma finrank_repCode3 : Module.finrank (ZMod 2) repCode3 = 1 :=
  finrank_span_singleton (by decide : allOnes3 ≠ 0)

private lemma hammingMinDist_repCode3 :
    Set.hammingMinDist (repCode3 : Set (Fin 3 → ZMod 2)) = 3 := by
  have hne : repCode3.toAddSubgroup ≠ ⊥ := by
    intro h
    have hmem : allOnes3 ∈ (⊥ : AddSubgroup (Fin 3 → ZMod 2)) :=
      h ▸ Submodule.subset_span (Set.mem_singleton allOnes3)
    exact (by decide : allOnes3 ≠ 0) (AddSubgroup.mem_bot.mp hmem)
  apply le_antisymm
  · exact (Set.hammingMinDist_le_hammingNorm repCode3.zero_mem
      (Submodule.subset_span (Set.mem_singleton allOnes3)) (by decide)).trans_eq (by decide)
  · refine (Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hx0 => ?_
    have hx' := (mem_repCode3Fin_iff x).mpr hx
    simp only [repCode3Fin, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact absurd rfl hx0
    · decide

private def majDec3 (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  if hammingNorm x ≤ 1 then 0 else allOnes3

private lemma majDec3_correct :
    ∀ c ∈ repCode3Fin, ∀ e : Fin 3 → ZMod 2, hammingDist e 0 ≤ 1 → majDec3 (c + e) = c := by
  decide

private lemma majDec3_coset_inv (x y : Fin 3 → ZMod 2) (h : -x + y ∈ repCode3) :
    x - majDec3 x = y - majDec3 y := by
  have hmem := (mem_repCode3Fin_iff (-x + y)).mpr h
  have hdec : ∀ a b : Fin 3 → ZMod 2, -a + b ∈ repCode3Fin → a - majDec3 a = b - majDec3 b := by
    decide
  exact hdec x y hmem

private def synDec3 : ((Fin 3 → ZMod 2) ⧸ repCode3) → (Fin 3 → ZMod 2) :=
  Quotient.lift (fun x => x - majDec3 x) fun x y h =>
    majDec3_coset_inv x y (QuotientAddGroup.leftRel_apply.mp h)

private lemma synDec3_correct :
    ∀ e : Fin 3 → ZMod 2, hammingNorm e ≤ 1 → synDec3 (repCode3.mkQ e) = e := by
  intro e he
  change e - majDec3 e = e
  simp [majDec3, he]

private lemma card_hammingBall_fin3_zmod2 :
    (hammingBall (Fin 3) (ZMod 2) 1 0).card = 4 := by
  decide

private lemma logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  norm_num

/-- Non-vacuity and sharpness for the `[3, 1, 3]_2` code-offset sketch: zero-error `1`-correctness,
minimum distance `3`, entropy loss at most `2` on every source, and exact equality `entropyLoss = 2`
on the uniform source matching the sphere-packing bound `log₂ |B_1| = log₂ 4 = 2`. -/
example :
    let ss := codeOffsetSketch repCode3Fin repCode3Fin_nonempty majDec3
    let W := uniformOfFintype (Fin 3 → ZMod 2)
    Set.hammingMinDist (repCode3 : Set (Fin 3 → ZMod 2)) = 3 ∧
      ss.Correct hammingDist 1 ∧
      (∀ U : PMF (Fin 3 → ZMod 2),
        minEntropy U - 2 ≤ avgMinEntropy ((ss.jointSketch U).map Prod.swap)) ∧
      minEntropy W - avgMinEntropy ((ss.jointSketch W).map Prod.swap) = 2 := by
  intro ss W
  have hcorr : ss.Correct hammingDist 1 :=
    codeOffsetSketch_correct repCode3Fin repCode3Fin_nonempty majDec3 hammingDist 1
      hammingDist_comm (fun x y z => by simp [hammingDist]) majDec3_correct
  have hub : ∀ U : PMF (Fin 3 → ZMod 2),
      minEntropy U - 2 ≤ avgMinEntropy ((ss.jointSketch U).map Prod.swap) := by
    intro U
    have h := codeOffsetSketch_linearCode_avgMinEntropy_ge repCode3 repCode3Fin
      mem_repCode3Fin_iff repCode3Fin_nonempty majDec3 U
    simp only [Fintype.card_fin, finrank_repCode3, ZMod.card, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h
    linarith
  have hlb : (2 : ℝ) ≤ minEntropy W - avgMinEntropy ((ss.jointSketch W).map Prod.swap) := by
    have h := secureSketch_hamming_entropyLoss_ge ss hcorr
    rw [card_hammingBall_eq 1 (fun _ => Classical.arbitrary (ZMod 2)) 0,
      card_hammingBall_fin3_zmod2, Nat.cast_ofNat, logb_two_four] at h
    exact h
  exact ⟨hammingMinDist_repCode3, hcorr, hub, by linarith [hub W, hlb]⟩

/-- Non-vacuity and sharpness for the `[3, 1, 3]_2` syndrome sketch: zero-error `1`-correctness,
entropy loss at most `2` on every source, and exact equality `entropyLoss = 2` on the uniform
source matching the sphere-packing bound `log₂ |B_1| = log₂ 4 = 2`. -/
example :
    let ss := syndromeSketch repCode3 synDec3
    let W := uniformOfFintype (Fin 3 → ZMod 2)
    ss.Correct hammingDist 1 ∧
      (∀ U : PMF (Fin 3 → ZMod 2),
        minEntropy U - 2 ≤ avgMinEntropy ((ss.jointSketch U).map Prod.swap)) ∧
      minEntropy W - avgMinEntropy ((ss.jointSketch W).map Prod.swap) = 2 := by
  intro ss W
  have hcorr : ss.Correct hammingDist 1 :=
    syndromeSketch_correct repCode3 synDec3 1 synDec3_correct
  have hub : ∀ U : PMF (Fin 3 → ZMod 2),
      minEntropy U - 2 ≤ avgMinEntropy ((ss.jointSketch U).map Prod.swap) := by
    intro U
    have h := syndromeSketch_avgMinEntropy_ge repCode3 synDec3 U
    simp only [Fintype.card_fin, finrank_repCode3, ZMod.card, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h
    linarith
  have hlb : (2 : ℝ) ≤ minEntropy W - avgMinEntropy ((ss.jointSketch W).map Prod.swap) := by
    have h := secureSketch_hamming_entropyLoss_ge ss hcorr
    rw [card_hammingBall_eq 1 (fun _ => Classical.arbitrary (ZMod 2)) 0,
      card_hammingBall_fin3_zmod2, Nat.cast_ofNat, logb_two_four] at h
    exact h
  exact ⟨hcorr, hub, by linarith [hub W, hlb]⟩

/-- End-to-end instantiation of `itFuzzyExtractor_of_secureSketch` and
`itFuzzyExtractor_computationallySecureFor` combining the `[3, 1, 3]_2` code-offset sketch with
`gfLinearHashProj 3 1` over `GaloisField 2 3`. -/
example :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
    ∃ (e : (Fin 3 → ZMod 2) ≃ GaloisField 2 3),
      let H : GaloisField 2 3 → (Fin 3 → ZMod 2) → (Fin 1 → Bool) :=
        fun s w => gfLinearHashProj 3 1 (by decide) (by decide) s (e w)
      let ss := codeOffsetSketch repCode3Fin repCode3Fin_nonempty majDec3
      let fe := ss.sketchAndExtract (fun w s => H s w)
      let W := uniformOfFintype (Fin 3 → ZMod 2)
      let _ : Fintype (SketchHelper (Fin 3 → ZMod 2) (GaloisField 2 3)) :=
        Fintype.ofEquiv _ (sketchHelperEquiv _ _).symm
      fe.Correct hammingDist 1 ∧
        dist (fe.realDistribution W) (fe.idealDistribution W) ≤ (1 / 2 : ℝ) ∧
        fe.ComputationallySecureFor
          {U | 1 ≤ avgMinEntropy ((ss.jointSketch U).map Prod.swap)} (fun _ => True)
          (1 / 2 : ℝ≥0) := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 3 → ZMod 2) = Fintype.card (GaloisField 2 3) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_eq_nat_card,
      GaloisField.card 2 3 (by decide)]
  let e : (Fin 3 → ZMod 2) ≃ GaloisField 2 3 := Fintype.equivOfCardEq hcard
  refine ⟨e, ?_⟩
  let _ : Fintype (SketchHelper (Fin 3 → ZMod 2) (GaloisField 2 3)) :=
    Fintype.ofEquiv _ (sketchHelperEquiv _ _).symm
  let H : GaloisField 2 3 → (Fin 3 → ZMod 2) → (Fin 1 → Bool) :=
    fun s w => gfLinearHashProj 3 1 (by decide) (by decide) s (e w)
  have hH : IsUniversalHashFamily H :=
    (isUniversalHashFamily_gfLinearHashProj 3 1 (by decide) (by decide)).comp_right_equiv e
  let ss := codeOffsetSketch repCode3Fin repCode3Fin_nonempty majDec3
  have hcorr : ss.Correct hammingDist 1 :=
    codeOffsetSketch_correct repCode3Fin repCode3Fin_nonempty majDec3 hammingDist 1
      hammingDist_comm (fun x y z => by simp [hammingDist]) majDec3_correct
  let W := uniformOfFintype (Fin 3 → ZMod 2)
  have hminW : minEntropy W = 3 := by
    rw [minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_ofNat]
  have hm' : (1 : ℝ) ≤ avgMinEntropy ((ss.jointSketch W).map Prod.swap) := by
    have h := codeOffsetSketch_linearCode_avgMinEntropy_ge repCode3 repCode3Fin
      mem_repCode3Fin_iff repCode3Fin_nonempty majDec3 W
    simp only [Fintype.card_fin, finrank_repCode3, ZMod.card, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    norm_num at h
    linarith
  have hbound : (1 / 2 : ℝ) *
      Real.sqrt ((Fintype.card (Fin 1 → Bool) : ℝ) * (2 : ℝ) ^ (-(1 : ℝ))) = 1 / 2 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat,
      Real.rpow_neg_one]
    norm_num
  have ⟨hfe_corr, hfe_dist⟩ := itFuzzyExtractor_of_secureSketch ss hcorr H hH W hm'
  refine ⟨hfe_corr, hbound ▸ hfe_dist, ?_⟩
  exact itFuzzyExtractor_computationallySecureFor ss H hH (by rw [hbound]; norm_num)

end RepetitionCodeWitness

end PaperLib.InformationTheory.Cryptography.SecureSketch
