module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.LogicalEntropy.Entropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Wyner's Common Information and Exact Common Entropy

Wyner's common information $J(X; Y)$ and exact common entropy $G(X; Y)$ for discrete joint
probability mass functions on finite product alphabets $X \times Y$ in base-$2$ bits, proved
under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.pmfShannonEntropyBase2`,
  `PaperLib.InformationTheory.pmfMutualInfoBase2`,
  `PaperLib.InformationTheory.condEntropyBase2Joint`,
  `PaperLib.InformationTheory.pmfJointMutualInfoBase2`: base-$2$ PMF Shannon entropy, mutual
  information, joint conditional entropy $H_2(X, Y \mid W)$, and joint mutual information
  $I_2((X, Y); W)$.
* `PaperLib.InformationTheory.IsAdmissibleAux`: Markov-chain admissibility predicate $X - W - Y$
  requiring `(X, Y)`-marginal $p$ and conditional factorization given $W$.
* `PaperLib.InformationTheory.fstProjAux`, `PaperLib.InformationTheory.sndProjAux`: canonical
  coordinate-projection admissible auxiliaries $W = X$ and $W = Y$.
* `PaperLib.InformationTheory.pmfWynerCommonInfoBase2Set`,
  `PaperLib.InformationTheory.pmfWynerCommonInfoBase2`: Wyner's achievable mutual-information
  set and Wyner's common information $J(p) = \inf_{X - W - Y} I_2((X, Y); W)$.
* `PaperLib.InformationTheory.commonEntropySet`,
  `PaperLib.InformationTheory.commonEntropy`: achievable auxiliary-entropy set and exact common
  entropy $G(p) = \inf_{X - W - Y} H_2(W)$.

## Main results

* `PaperLib.InformationTheory.condProb_eq_prod_of_isAdmissibleAux`,
  `PaperLib.InformationTheory.fiberCond_map_fst_eq_prod_of_isAdmissibleAux`,
  `PaperLib.InformationTheory.isAdmissibleAux_iff_condMutualInfoRVReal_eq_zero`: fiberwise
  product-law and vanishing conditional mutual information $I(X; Y \mid W) = 0$
  characterizations of `PaperLib.InformationTheory.IsAdmissibleAux`.
* `PaperLib.InformationTheory.le_pmfWynerCommonInfoBase2_of_forall_type`,
  `PaperLib.InformationTheory.le_commonEntropy_of_forall_type`: universal alphabet-transfer
  lower-bound principles across arbitrary finite auxiliary universes.
* `PaperLib.InformationTheory.pmfWynerCommonInfoBase2_nonneg`,
  `PaperLib.InformationTheory.pmfMutualInfoBase2_le_pmfWynerCommonInfoBase2`,
  `PaperLib.InformationTheory.pmfWynerCommonInfoBase2_le_commonEntropy`,
  `PaperLib.InformationTheory.commonEntropy_le_min_entropy`,
  `PaperLib.InformationTheory.pmfWynerCommonInfoBase2_le_min_entropy`: fundamental sandwich
  inequalities $0 \le I_2(p) \le J(p) \le G(p) \le \min(H_2(X), H_2(Y))$.
* `PaperLib.InformationTheory.pmfWynerCommonInfoBase2_map_swap`,
  `PaperLib.InformationTheory.commonEntropy_map_swap`,
  `PaperLib.InformationTheory.pmfWynerCommonInfoBase2_map_prodCongr`,
  `PaperLib.InformationTheory.commonEntropy_map_prodCongr`: coordinate-swap symmetry and
  product-bijection invariance.
* `PaperLib.InformationTheory.pmfWynerCommonInfoBase2_prod`,
  `PaperLib.InformationTheory.commonEntropy_prod`,
  `PaperLib.InformationTheory.exists_bool_pmfWynerCommonInfoBase2_zero_and_one`: product
  vanishing and binary separation witnesses attaining $(0, 0)$ and $(1, 1)$.

## References

* A. D. Wyner, *The common information of two dependent random variables* (1975), *IEEE
  Transactions on Information Theory* 21, 163–179, doi:10.1109/tit.1975.1055346.
* G. R. Kumar, C. T. Li, and A. El Gamal, *Exact common information* (2014), *2014 IEEE
  International Symposium on Information Theory*, doi:10.1109/isit.2014.6874815.
* A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory* (2010),
  arXiv:1001.3404, doi:10.48550/arxiv.1001.3404.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), 2nd ed., Cambridge University Press, ISBN 978-0-521-19681-9.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section PMFHelpers
private lemma pmf_map_eq_self {α : Type*} (q : PMF α) {f : α → α} (hf : ∀ a, f a = a) :
    q.map f = q := by rw [show f = id from funext hf, PMF.map_id]

private lemma pmf_map_equiv_apply {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    q.map e b = q (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · exact fun a ha ↦ by simp [show b ≠ e a from fun h ↦ ha (e.eq_symm_apply.2 h.symm)]

private lemma pmf_map_equiv_inj {α β : Type*} (e : α ≃ β) {q₁ q₂ : PMF α}
    (h : q₁.map e = q₂.map e) : q₁ = q₂ := by
  ext a; simpa only [pmf_map_equiv_apply, e.symm_apply_apply] using congrArg (fun q ↦ q (e a)) h

private lemma pmf_apply_eq_zero_of_map_fst_eq_zero {α β : Type*} [Finite β] (q : PMF (α × β))
    {a : α} (ha : q.map Prod.fst a = 0) (b : β) : q (a, b) = 0 := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [PMF.map_fst_apply_fintype, Finset.sum_eq_zero_iff] at ha; exact ha b (Finset.mem_univ b)

private lemma pmf_apply_eq_zero_of_map_snd_eq_zero {α β : Type*} [Finite α] (q : PMF (α × β))
    {b : β} (hb : q.map Prod.snd b = 0) (a : α) : q (a, b) = 0 := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.map_snd_apply_fintype, Finset.sum_eq_zero_iff] at hb; exact hb a (Finset.mem_univ a)

private lemma pmf_toMeasure_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : PMF α) (q : PMF β) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  classical
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [(p.prod q).toMeasure_apply (hs.prod ht), _root_.tsum_prod', p.toMeasure_apply hs,
    q.toMeasure_apply ht, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x ↦ ?_; simp_rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;>
    simp [Set.indicator, Set.mem_prod, hx, hy, PMF.prod_apply]

private lemma pmf_eq_pure_of_apply_eq_one {α : Type*} {q : PMF α} {a : α} (h1 : q a = 1) :
    q = PMF.pure a := by
  have hs := (q.apply_eq_one_iff a).1 h1
  ext x; by_cases hx : x = a <;> simp [PMF.apply_eq_zero_iff, hs, hx, h1]
end PMFHelpers

/-! ### 1. Base-2 PMF Shannon entropy, mutual information, and conditional entropy -/

section Base2PMF
variable {U V X Y W X' Y' W' : Type*}
/-- Base-2 discrete Shannon entropy $H_2(q)$ of `q : PMF U` on a finite type `U`. -/
def pmfShannonEntropyBase2 [Fintype U] (q : PMF U) : ℝ := shannonEntropyBase2 q.toProbDist

/-- Definitional unfolding of `pmfShannonEntropyBase2`. -/
lemma pmfShannonEntropyBase2_def [Fintype U] (q : PMF U) :
    pmfShannonEntropyBase2 q = shannonEntropyBase2 q.toProbDist := by rw [pmfShannonEntropyBase2]

/-- `pmfShannonEntropyBase2` coincides with `pmfEntropyBase 2`. -/
theorem pmfShannonEntropyBase2_eq_pmfEntropyBase [Fintype U] (q : PMF U) :
    pmfShannonEntropyBase2 q = pmfEntropyBase 2 q :=
  by rw [pmfShannonEntropyBase2_def]; exact shannonEntropyBase2_eq_pmfEntropyBase q

/-- `pmfShannonEntropyBase2` equals `(Real.log 2)⁻¹ * pmfShannonEntropyReal q`. -/
theorem pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal [Fintype U]
    (q : PMF U) : pmfShannonEntropyBase2 q = (Real.log 2)⁻¹ * pmfShannonEntropyReal q := by
  rw [pmfShannonEntropyBase2_eq_pmfEntropyBase, pmfEntropyBase_def, pmfShannonEntropyReal_def,
    div_eq_inv_mul]; norm_num

/-- Bridge between `pmfShannonEntropyBase2` and measure-theoretic `shannonEntropyReal`. -/
theorem pmfShannonEntropyBase2_eq_inv_log_two_mul_shannonEntropyReal [Fintype U]
    [MeasurableSpace U] [MeasurableSingletonClass U] (q : PMF U) :
    pmfShannonEntropyBase2 q = (Real.log 2)⁻¹ * shannonEntropyReal q.toMeasure := by
  rw [pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal,
    shannonEntropyReal_toMeasure]

/-- Base-2 Shannon entropy of a Dirac point mass `PMF.pure a` vanishes. -/
@[simp, grind =] lemma pmfShannonEntropyBase2_pure [Fintype U] (a : U) :
    pmfShannonEntropyBase2 (PMF.pure a) = 0 :=
  by rw [pmfShannonEntropyBase2_eq_pmfEntropyBase, pmfEntropyBase_pure]

/-- Base-2 Shannon entropy of a PMF on a finite type is nonnegative. -/
theorem pmfShannonEntropyBase2_nonneg [Fintype U] (q : PMF U) : 0 ≤ pmfShannonEntropyBase2 q := by
  rw [pmfShannonEntropyBase2_eq_pmfEntropyBase]; exact pmfEntropyBase_nonneg 2 q

/-- Base-2 Shannon entropy vanishes iff `q` is a Dirac point mass. -/
theorem pmfShannonEntropyBase2_eq_zero_iff [Fintype U] (q : PMF U) :
    pmfShannonEntropyBase2 q = 0 ↔ ∃ a : U, q = PMF.pure a := by
  have hlog : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (Real.log_pos (by norm_num)).ne'
  rw [pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal, mul_eq_zero,
    or_iff_right hlog, pmfShannonEntropyReal_eq_zero_iff]

/-- Deterministic pushforward contraction for base-2 PMF Shannon entropy. -/
theorem pmfShannonEntropyBase2_map_le [Fintype U] [Fintype V] (q : PMF U) (f : U → V) :
    pmfShannonEntropyBase2 (q.map f) ≤ pmfShannonEntropyBase2 q := by
  simp only [pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal]
  gcongr; exact pmfShannonEntropyReal_map_le q f

/-- Support-injectivity criterion for pushforward preservation of `pmfShannonEntropyBase2`. -/
theorem pmfShannonEntropyBase2_map_eq_iff [Fintype U] [Fintype V] (q : PMF U) (f : U → V) :
    pmfShannonEntropyBase2 (q.map f) = pmfShannonEntropyBase2 q ↔ Set.InjOn f q.support := by
  have hlog : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (Real.log_pos (by norm_num)).ne'
  simp only [pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal,
    mul_right_inj' hlog, pmfShannonEntropyReal_map_eq_iff]

/-- Pushforward along an injective map preserves `pmfShannonEntropyBase2`. -/
theorem pmfShannonEntropyBase2_map_of_injective [Fintype U] [Fintype V] (q : PMF U) {f : U → V}
    (hf : Function.Injective f) : pmfShannonEntropyBase2 (q.map f) = pmfShannonEntropyBase2 q :=
  (pmfShannonEntropyBase2_map_eq_iff q f).2 hf.injOn

/-- Pushforward along a bijection preserves `pmfShannonEntropyBase2`. -/
theorem pmfShannonEntropyBase2_map_equiv [Fintype U] [Fintype V] (q : PMF U) (e : U ≃ V) :
    pmfShannonEntropyBase2 (q.map e) = pmfShannonEntropyBase2 q :=
  pmfShannonEntropyBase2_map_of_injective q e.injective

/-- Upper bound `pmfShannonEntropyBase2 q ≤ Real.logb 2 (Fintype.card U)`. -/
theorem pmfShannonEntropyBase2_le_logb_card [Fintype U] (q : PMF U) :
    pmfShannonEntropyBase2 q ≤ Real.logb 2 (Fintype.card U) := by
  rw [pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal, Real.logb, div_eq_inv_mul]
  gcongr; exact pmfShannonEntropyReal_le_log_card q

/-- Base-2 Shannon entropy of the uniform law on a type of cardinality `2 ^ m` equals `m`. -/
theorem pmfShannonEntropyBase2_uniform_two_pow [Fintype U] {m : ℕ}
    (hcard : Fintype.card U = 2 ^ m) :
    have _ : Nonempty U := Fintype.card_pos_iff.mp (hcard ▸ pow_pos (by decide) m)
    pmfShannonEntropyBase2 (PMF.uniformFintype U) = m := by
  intro _; rw [pmfShannonEntropyBase2_def, ← shannonEntropyBase2_uniform_two_pow hcard]
  congr 1; ext u; simp [PMF.toProbDist_apply, PMF.uniformFintype_apply]

/-- Base-2 mutual information $I_2(X; Y) = H_2(p_X) + H_2(p_Y) - H_2(p)$ of `p : PMF (X × Y)`. -/
def pmfMutualInfoBase2 [Fintype X] [Fintype Y] (p : PMF (X × Y)) : ℝ :=
  pmfShannonEntropyBase2 (p.map Prod.fst) + pmfShannonEntropyBase2 (p.map Prod.snd) -
    pmfShannonEntropyBase2 p

/-- Definitional unfolding of `pmfMutualInfoBase2`. -/
lemma pmfMutualInfoBase2_def [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfMutualInfoBase2 p = pmfShannonEntropyBase2 (p.map Prod.fst) +
      pmfShannonEntropyBase2 (p.map Prod.snd) - pmfShannonEntropyBase2 p :=
  by rw [pmfMutualInfoBase2]

/-- Bridge between `pmfMutualInfoBase2` and measure-theoretic `mutualInfo`. -/
theorem pmfMutualInfoBase2_eq_inv_log_two_mul_mutualInfo [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : PMF (X × Y)) :
    pmfMutualInfoBase2 p = (Real.log 2)⁻¹ * (mutualInfo p.toMeasure).toReal := by
  rw [pmfMutualInfoBase2_def, toReal_mutualInfo_eq p.toMeasure,
    Measure.fst, PMF.toMeasure_map Prod.fst p measurable_fst,
    Measure.snd, PMF.toMeasure_map Prod.snd p measurable_snd]
  simp only [pmfShannonEntropyBase2_eq_inv_log_two_mul_shannonEntropyReal]; ring

/-- Base-2 mutual information of a joint PMF on finite types is nonnegative. -/
theorem pmfMutualInfoBase2_nonneg [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    0 ≤ pmfMutualInfoBase2 p := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfMutualInfoBase2_eq_inv_log_two_mul_mutualInfo]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le) ENNReal.toReal_nonneg

/-- Base-2 mutual information of an independent product `pX.prod pY` vanishes. -/
@[simp, grind =] theorem pmfMutualInfoBase2_prod [Fintype X] [Fintype Y] (pX : PMF X)
    (pY : PMF Y) : pmfMutualInfoBase2 (pX.prod pY) = 0 := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfMutualInfoBase2_eq_inv_log_two_mul_mutualInfo, pmf_toMeasure_prod, mutualInfo_prod,
    ENNReal.toReal_zero, mul_zero]

/-- Base-2 mutual information is bounded above by the first marginal entropy. -/
theorem pmfMutualInfoBase2_le_entropy_fst [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfMutualInfoBase2 p ≤ pmfShannonEntropyBase2 (p.map Prod.fst) := by
  rw [pmfMutualInfoBase2_def]; linarith [pmfShannonEntropyBase2_map_le p Prod.snd]

/-- Base-2 mutual information is bounded above by the second marginal entropy. -/
theorem pmfMutualInfoBase2_le_entropy_snd [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfMutualInfoBase2 p ≤ pmfShannonEntropyBase2 (p.map Prod.snd) := by
  rw [pmfMutualInfoBase2_def]; linarith [pmfShannonEntropyBase2_map_le p Prod.fst]

/-- Base-2 mutual information is invariant under product bijections. -/
theorem pmfMutualInfoBase2_map_prodCongr [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (p : PMF (X × Y)) :
    pmfMutualInfoBase2 (p.map (Equiv.prodCongr eX eY)) = pmfMutualInfoBase2 p := by
  rw [pmfMutualInfoBase2_def, pmfMutualInfoBase2_def,
    show (p.map (Equiv.prodCongr eX eY)).map Prod.fst = (p.map Prod.fst).map eX from by
      rw [PMF.map_comp, PMF.map_comp]; rfl,
    show (p.map (Equiv.prodCongr eX eY)).map Prod.snd = (p.map Prod.snd).map eY from by
      rw [PMF.map_comp, PMF.map_comp]; rfl,
    pmfShannonEntropyBase2_map_equiv _ eX, pmfShannonEntropyBase2_map_equiv _ eY,
    pmfShannonEntropyBase2_map_equiv _ (Equiv.prodCongr eX eY)]

/-- Base-2 joint conditional Shannon entropy $H_2(X, Y \mid W)$ of `P : PMF ((X × Y) × W)`. -/
def condEntropyBase2Joint [Fintype X] [Fintype Y] [Fintype W] (P : PMF ((X × Y) × W)) : ℝ :=
  ∑ w : W, if hw : P.map Prod.snd w ≠ 0 then (P.map Prod.snd w).toReal *
    pmfShannonEntropyBase2 ((P.fiberCond Prod.snd w hw).map Prod.fst) else 0

/-- Definitional unfolding of `condEntropyBase2Joint`. -/
lemma condEntropyBase2Joint_def [Fintype X] [Fintype Y] [Fintype W] (P : PMF ((X × Y) × W)) :
    condEntropyBase2Joint P = ∑ w : W, if hw : P.map Prod.snd w ≠ 0 then
      (P.map Prod.snd w).toReal *
        pmfShannonEntropyBase2 ((P.fiberCond Prod.snd w hw).map Prod.fst)
    else 0 := by rw [condEntropyBase2Joint]

/-- Base-2 joint conditional Shannon entropy is nonnegative. -/
theorem condEntropyBase2Joint_nonneg [Fintype X] [Fintype Y] [Fintype W]
    (P : PMF ((X × Y) × W)) : 0 ≤ condEntropyBase2Joint P := by
  rw [condEntropyBase2Joint_def]; refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyBase2_nonneg _); rfl]

/-- Difference formula $H_2(X, Y \mid W) = H_2(X, Y, W) - H_2(W)$ via Shannon grouping. -/
theorem condEntropyBase2Joint_eq_sub [Fintype X] [Fintype Y] [Fintype W]
    (P : PMF ((X × Y) × W)) :
    condEntropyBase2Joint P =
      pmfShannonEntropyBase2 P - pmfShannonEntropyBase2 (P.map Prod.snd) := by
  have hgrp := congrArg ((Real.log 2)⁻¹ * ·) (pmfShannonEntropyReal_grouping P Prod.snd)
  have hsum : condEntropyBase2Joint P = (Real.log 2)⁻¹ * ∑ w : W, if hw : P.map Prod.snd w ≠ 0
      then (P.map Prod.snd w).toReal * pmfShannonEntropyReal (P.fiberCond Prod.snd w hw)
      else 0 := by
    rw [condEntropyBase2Joint_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hw
    · have hfib : pmfShannonEntropyReal ((P.fiberCond Prod.snd w hw).map Prod.fst) =
          pmfShannonEntropyReal (P.fiberCond Prod.snd w hw) := by
        rw [pmfShannonEntropyReal_map_eq_iff]; intro z₁ hz₁ z₂ hz₂ h12
        rw [PMF.support_fiberCond] at hz₁ hz₂; exact Prod.ext h12 (hz₁.1.trans hz₂.1.symm)
      rw [pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal, hfib]; ring
    · simp
  simp only [pmfShannonEntropyBase2_eq_inv_log_two_mul_pmfShannonEntropyReal]; linarith

/-- Bridge between `condEntropyBase2Joint` and measure-theoretic `condEntropyReal`. -/
theorem condEntropyBase2Joint_eq_inv_log_two_mul_condEntropyReal [Fintype X] [Fintype Y]
    [Fintype W] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace W] [MeasurableSingletonClass W]
    (P : PMF ((X × Y) × W)) :
    condEntropyBase2Joint P = (Real.log 2)⁻¹ * condEntropyReal P.toMeasure := by
  have hchain :=
    congrArg ((Real.log 2)⁻¹ * ·) (shannonEntropyReal_eq_snd_add_condEntropyReal P.toMeasure)
  rw [condEntropyBase2Joint_eq_sub, pmfShannonEntropyBase2_eq_inv_log_two_mul_shannonEntropyReal,
    pmfShannonEntropyBase2_eq_inv_log_two_mul_shannonEntropyReal,
    ← PMF.toMeasure_map Prod.snd P measurable_snd, ← Measure.snd]; linarith

/-- Base-2 joint mutual information $I_2((X, Y); W) = H_2(X, Y) - H_2(X, Y \mid W)$. -/
def pmfJointMutualInfoBase2 [Fintype X] [Fintype Y] [Fintype W] (P : PMF ((X × Y) × W)) : ℝ :=
  pmfShannonEntropyBase2 (P.map Prod.fst) - condEntropyBase2Joint P

/-- Definitional unfolding of `pmfJointMutualInfoBase2`. -/
lemma pmfJointMutualInfoBase2_def [Fintype X] [Fintype Y] [Fintype W] (P : PMF ((X × Y) × W)) :
    pmfJointMutualInfoBase2 P = pmfShannonEntropyBase2 (P.map Prod.fst) -
      condEntropyBase2Joint P := by rw [pmfJointMutualInfoBase2]

/-- Conditional entropy decomposition identity when `P.map Prod.fst = p`. -/
theorem pmfJointMutualInfoBase2_eq_sub_condEntropyBase2Joint [Fintype X] [Fintype Y] [Fintype W]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} (hp : P.map Prod.fst = p) :
    pmfJointMutualInfoBase2 P = pmfShannonEntropyBase2 p - condEntropyBase2Joint P :=
  by rw [pmfJointMutualInfoBase2_def, hp]

/-- Symmetric decomposition $I_2((X, Y); W) = H_2(X, Y) + H_2(W) - H_2(X, Y, W)$. -/
theorem pmfJointMutualInfoBase2_eq_add_sub [Fintype X] [Fintype Y] [Fintype W]
    (P : PMF ((X × Y) × W)) :
    pmfJointMutualInfoBase2 P = pmfShannonEntropyBase2 (P.map Prod.fst) +
      pmfShannonEntropyBase2 (P.map Prod.snd) - pmfShannonEntropyBase2 P := by
  rw [pmfJointMutualInfoBase2_def, condEntropyBase2Joint_eq_sub]; ring

/-- `pmfJointMutualInfoBase2 P` coincides with `pmfMutualInfoBase2 P`. -/
theorem pmfJointMutualInfoBase2_eq_pmfMutualInfoBase2 [Fintype X] [Fintype Y] [Fintype W]
    (P : PMF ((X × Y) × W)) : pmfJointMutualInfoBase2 P = pmfMutualInfoBase2 P :=
  by rw [pmfJointMutualInfoBase2_eq_add_sub, pmfMutualInfoBase2_def]

/-- Bridge between `pmfJointMutualInfoBase2` and measure-theoretic `mutualInfoRV`. -/
theorem pmfJointMutualInfoBase2_eq_inv_log_two_mul_mutualInfoRV [Fintype X] [Fintype Y]
    [Fintype W] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace W] [MeasurableSingletonClass W]
    (P : PMF ((X × Y) × W)) : pmfJointMutualInfoBase2 P =
      (Real.log 2)⁻¹ * (mutualInfoRV Prod.fst Prod.snd P.toMeasure).toReal := by
  rw [pmfJointMutualInfoBase2_eq_pmfMutualInfoBase2,
    pmfMutualInfoBase2_eq_inv_log_two_mul_mutualInfo, mutualInfoRV_def,
    show (fun z : (X × Y) × W ↦ (z.1, z.2)) = id from rfl, Measure.map_id]

/-- `pmfJointMutualInfoBase2 P` is nonnegative. -/
theorem pmfJointMutualInfoBase2_nonneg [Fintype X] [Fintype Y] [Fintype W]
    (P : PMF ((X × Y) × W)) : 0 ≤ pmfJointMutualInfoBase2 P :=
  (pmfJointMutualInfoBase2_eq_pmfMutualInfoBase2 P).symm ▸ pmfMutualInfoBase2_nonneg P

/-- `pmfJointMutualInfoBase2 P` is bounded above by the auxiliary entropy `H_2(W)`. -/
theorem pmfJointMutualInfoBase2_le_entropy_snd [Fintype X] [Fintype Y] [Fintype W]
    (P : PMF ((X × Y) × W)) :
    pmfJointMutualInfoBase2 P ≤ pmfShannonEntropyBase2 (P.map Prod.snd) :=
  (pmfJointMutualInfoBase2_eq_pmfMutualInfoBase2 P).symm ▸ pmfMutualInfoBase2_le_entropy_snd P

/-- Equivalence invariance of `pmfJointMutualInfoBase2` under product bijections. -/
theorem pmfJointMutualInfoBase2_map_prodCongr [Fintype X] [Fintype Y] [Fintype W]
    [Fintype X'] [Fintype Y'] [Fintype W'] (eX : X ≃ X') (eY : Y ≃ Y') (eW : W ≃ W')
    (P : PMF ((X × Y) × W)) : pmfJointMutualInfoBase2 (P.map (Equiv.prodCongr
      (Equiv.prodCongr eX eY) eW)) = pmfJointMutualInfoBase2 P := by
  simp only [pmfJointMutualInfoBase2_eq_pmfMutualInfoBase2]
  exact pmfMutualInfoBase2_map_prodCongr (Equiv.prodCongr eX eY) eW P
end Base2PMF

/-! ### 2. Admissible auxiliaries and coordinate projections -/

section AdmissibleAux
variable {X Y W X' Y' W' : Type*}
/-- Admissibility of an auxiliary variable $W$ (`P : PMF ((X × Y) × W)`) for `p : PMF (X × Y)`:
the `(X, Y)` marginal equals `p` and $X \perp Y \mid W$ (the Markov chain $X - W - Y$). -/
def IsAdmissibleAux [Fintype X] [Fintype Y] (p : PMF (X × Y)) (P : PMF ((X × Y) × W)) : Prop :=
  P.map Prod.fst = p ∧ ∀ (w : W), P.map Prod.snd w ≠ 0 → ∀ (x : X) (y : Y),
    (P ((x, y), w)).toReal * (P.map Prod.snd w).toReal =
      (∑ y' : Y, (P ((x, y'), w)).toReal) * (∑ x' : X, (P ((x', y), w)).toReal)

/-- Definitional unfolding of `IsAdmissibleAux`. -/
lemma isAdmissibleAux_def [Fintype X] [Fintype Y] (p : PMF (X × Y)) (P : PMF ((X × Y) × W)) :
    IsAdmissibleAux p P = (P.map Prod.fst = p ∧
      ∀ (w : W), P.map Prod.snd w ≠ 0 → ∀ (x : X) (y : Y),
        (P ((x, y), w)).toReal * (P.map Prod.snd w).toReal =
          (∑ y' : Y, (P ((x, y'), w)).toReal) * (∑ x' : X, (P ((x', y), w)).toReal)) := by
  rw [IsAdmissibleAux]

/-- Characterization of `IsAdmissibleAux`. -/
@[grind =] lemma isAdmissibleAux_iff [Fintype X] [Fintype Y]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} : IsAdmissibleAux p P ↔ P.map Prod.fst = p ∧
      ∀ (w : W), P.map Prod.snd w ≠ 0 → ∀ (x : X) (y : Y),
        (P ((x, y), w)).toReal * (P.map Prod.snd w).toReal =
          (∑ y' : Y, (P ((x, y'), w)).toReal) * (∑ x' : X, (P ((x', y), w)).toReal) := by
  rw [isAdmissibleAux_def]

/-- Unguarded Markov factorization characterization of `IsAdmissibleAux`. -/
theorem isAdmissibleAux_iff_forall [Fintype X] [Fintype Y]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} :
    IsAdmissibleAux p P ↔ P.map Prod.fst = p ∧ ∀ (x : X) (y : Y) (w : W),
      (P ((x, y), w)).toReal * (P.map Prod.snd w).toReal =
        (∑ y' : Y, (P ((x, y'), w)).toReal) * (∑ x' : X, (P ((x', y), w)).toReal) := by
  rw [isAdmissibleAux_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y w ↦ ?_, fun h w _ x y ↦ h x y w⟩
  by_cases hw : P.map Prod.snd w = 0
  · simp [hw, fun x' y' ↦ pmf_apply_eq_zero_of_map_snd_eq_zero P hw (x', y')]
  · exact h w hw x y

private lemma fiberCond_map_fst_apply (P : PMF ((X × Y) × W)) (w : W)
    (hw : P.map Prod.snd w ≠ 0) (x : X) (y : Y) :
    ((P.fiberCond Prod.snd w hw).map Prod.fst) (x, y) = P ((x, y), w) * (P.map Prod.snd w)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single ((x, y), w)]
  · simp
  · rintro ⟨⟨x', y'⟩, w'⟩ hne; rcases eq_or_ne w' w with rfl | hw' <;>
      [simp [show (x, y) ≠ (x', y') from fun h ↦ hne (Prod.ext h.symm rfl)]; simp [hw']]

/-- Conditional probability factorization on each positively weighted fiber of `P`. -/
theorem condProb_eq_prod_of_isAdmissibleAux [Fintype X] [Fintype Y]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} (hP : IsAdmissibleAux p P)
    {w : W} (hw : P.map Prod.snd w ≠ 0) (x : X) (y : Y) :
    (((P.fiberCond Prod.snd w hw).map Prod.fst) (x, y)).toReal =
      (((P.fiberCond Prod.snd w hw).map Prod.fst).map Prod.fst x).toReal *
        (((P.fiberCond Prod.snd w hw).map Prod.fst).map Prod.snd y).toReal := by
  set q := (P.fiberCond Prod.snd w hw).map Prod.fst
  have hw_pos : 0 < (P.map Prod.snd w).toReal :=
    ENNReal.toReal_pos hw ((P.map Prod.snd).apply_ne_top w)
  have hq : ∀ a b, (q (a, b)).toReal =
      (P ((a, b), w)).toReal / (P.map Prod.snd w).toReal := fun a b ↦ by
    rw [fiberCond_map_fst_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
  have hqx : (q.map Prod.fst x).toReal =
      (∑ y' : Y, (P ((x, y'), w)).toReal) / (P.map Prod.snd w).toReal := by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ q.apply_ne_top _]
    simp_rw [hq, ← Finset.sum_div]
  have hqy : (q.map Prod.snd y).toReal =
      (∑ x' : X, (P ((x', y), w)).toReal) / (P.map Prod.snd w).toReal := by
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ q.apply_ne_top _]
    simp_rw [hq, ← Finset.sum_div]
  rw [hq x y, hqx, hqy]; field_simp [hw_pos.ne']; exact (isAdmissibleAux_iff.1 hP).2 w hw x y

/-- Fiberwise product law characterization for an admissible auxiliary. -/
theorem fiberCond_map_fst_eq_prod_of_isAdmissibleAux [Fintype X] [Fintype Y]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} (hP : IsAdmissibleAux p P)
    {w : W} (hw : P.map Prod.snd w ≠ 0) :
    (P.fiberCond Prod.snd w hw).map Prod.fst =
      (((P.fiberCond Prod.snd w hw).map Prod.fst).map Prod.fst).prod
        (((P.fiberCond Prod.snd w hw).map Prod.fst).map Prod.snd) := by
  ext ⟨x, y⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    PMF.prod_apply, ENNReal.toReal_mul]; exact condProb_eq_prod_of_isAdmissibleAux hP hw x y

/-- Measure-theoretic characterization of `IsAdmissibleAux` via $I(X; Y \mid W) = 0$. -/
theorem isAdmissibleAux_iff_condMutualInfoRVReal_eq_zero [Fintype X] [Fintype Y] [Fintype W]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace W] [MeasurableSingletonClass W]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} :
    IsAdmissibleAux p P ↔ P.map Prod.fst = p ∧
      condMutualInfoRVReal (fun z : (X × Y) × W ↦ z.1.1)
        (fun z : (X × Y) × W ↦ z.1.2) Prod.snd P.toMeasure = 0 := by
  let U : (X × Y) × W → X := fun z ↦ z.1.1; let V : (X × Y) × W → Y := fun z ↦ z.1.2
  have hU : AEMeasurable U P.toMeasure := (measurable_fst.comp measurable_fst).aemeasurable
  have hV : AEMeasurable V P.toMeasure := (measurable_snd.comp measurable_fst).aemeasurable
  have hZ : AEMeasurable (Prod.snd : (X × Y) × W → W) P.toMeasure := measurable_snd.aemeasurable
  rw [isAdmissibleAux_iff_forall, condMutualInfoRVReal_eq_zero_iff hU hV hZ]
  refine and_congr_right fun _ ↦ ?_
  have hZW : ∀ w, P.toMeasure.real (Prod.snd ⁻¹' {w}) = (P.map Prod.snd w).toReal := fun w ↦ by
    rw [Measure.real, ← Measure.map_apply measurable_snd (measurableSet_singleton w),
      ← (PMF.toMeasure_map Prod.snd P measurable_snd).symm,
      (P.map Prod.snd).toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hXYZ : ∀ x y w, P.toMeasure.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ Prod.snd ⁻¹' {w})) =
      (P ((x, y), w)).toReal := fun x y w ↦ by
    rw [show U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ Prod.snd ⁻¹' {w}) = {((x, y), w)} by
      ext ⟨⟨_, _⟩, _⟩; simp [U, V, Prod.ext_iff, and_assoc],
      Measure.real, P.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hfin : ∀ s : Finset ((X × Y) × W),
      P.toMeasure.real (s : Set ((X × Y) × W)) = ∑ z ∈ s, (P z).toReal := fun s ↦ by
    rw [Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P.toMeasure _]
    simp [P.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hXZ : ∀ x w, P.toMeasure.real (U ⁻¹' {x} ∩ Prod.snd ⁻¹' {w}) =
      ∑ y' : Y, (P ((x, y'), w)).toReal := fun x w ↦ by
    rw [show U ⁻¹' {x} ∩ Prod.snd ⁻¹' {w} = (((({x} : Finset X) ×ˢ (Finset.univ : Finset Y))
      ×ˢ ({w} : Finset W) : Finset _) : Set ((X × Y) × W)) by ext ⟨⟨_, _⟩, _⟩; simp [U, eq_comm],
      hfin]; simp
  have hYZ : ∀ y w, P.toMeasure.real (V ⁻¹' {y} ∩ Prod.snd ⁻¹' {w}) =
      ∑ x' : X, (P ((x', y), w)).toReal := fun y w ↦ by
    rw [show V ⁻¹' {y} ∩ Prod.snd ⁻¹' {w} = ((((Finset.univ : Finset X) ×ˢ ({y} : Finset Y))
      ×ˢ ({w} : Finset W) : Finset _) : Set ((X × Y) × W)) by ext ⟨⟨_, _⟩, _⟩; simp [V, eq_comm],
      hfin]; simp
  simp_rw [hXYZ, hZW, hXZ, hYZ]

/-- Admissibility is preserved under pushing forward along bijections on both `(X, Y)` and `W`. -/
theorem isAdmissibleAux_map_prodCongr [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (eW : W ≃ W') (p : PMF (X × Y)) (P : PMF ((X × Y) × W)) :
    IsAdmissibleAux (p.map (Equiv.prodCongr eX eY))
        (P.map (Equiv.prodCongr (Equiv.prodCongr eX eY) eW)) ↔ IsAdmissibleAux p P := by
  let eXY := Equiv.prodCongr eX eY; let e := Equiv.prodCongr eXY eW
  change IsAdmissibleAux (p.map eXY) (P.map e) ↔ IsAdmissibleAux p P
  have hsnd : ∀ w', (P.map e).map Prod.snd w' = P.map Prod.snd (eW.symm w') := fun w' ↦ by
    rw [show (P.map e).map Prod.snd = (P.map Prod.snd).map eW from by
      rw [PMF.map_comp, PMF.map_comp]; rfl, pmf_map_equiv_apply]
  rw [isAdmissibleAux_iff_forall, isAdmissibleAux_iff_forall]; refine and_congr ?_ ?_
  · rw [show (P.map e).map Prod.fst = (P.map Prod.fst).map eXY from by
      rw [PMF.map_comp, PMF.map_comp]; rfl]
    exact ⟨fun h ↦ pmf_map_equiv_inj eXY h, fun h ↦ by rw [h]⟩
  · simp only [hsnd, show ∀ a b c, P.map e ((a, b), c) = P ((eX.symm a, eY.symm b), eW.symm c)
      from fun a b c ↦ pmf_map_equiv_apply P e ((a, b), c)]
    refine ⟨fun h x y w ↦ ?_, fun h x' y' w' ↦ ?_⟩
    · have hw := h (eX x) (eY y) (eW w)
      simp only [eX.symm_apply_apply, eY.symm_apply_apply, eW.symm_apply_apply] at hw
      rwa [Equiv.sum_comp eY.symm fun y' ↦ (P ((x, y'), w)).toReal,
        Equiv.sum_comp eX.symm fun x' ↦ (P ((x', y), w)).toReal] at hw
    · rw [Equiv.sum_comp eY.symm fun y ↦ (P ((eX.symm x', y), eW.symm w')).toReal,
        Equiv.sum_comp eX.symm fun x ↦ (P ((x, eY.symm y'), eW.symm w')).toReal]
      exact h (eX.symm x') (eY.symm y') (eW.symm w')

/-- Admissibility is preserved under pushing `W` forward along a bijection `W ≃ W'`. -/
theorem isAdmissibleAux_map_equiv_right [Fintype X] [Fintype Y]
    (eW : W ≃ W') (p : PMF (X × Y)) (P : PMF ((X × Y) × W)) :
    IsAdmissibleAux p (P.map (Equiv.prodCongr (Equiv.refl (X × Y)) eW)) ↔
      IsAdmissibleAux p P := by
  have h1 := isAdmissibleAux_map_prodCongr (Equiv.refl X) (Equiv.refl Y) eW p P
  rwa [show p.map (Equiv.prodCongr (Equiv.refl X) (Equiv.refl Y)) = p from
      pmf_map_eq_self p fun ⟨_, _⟩ ↦ rfl,
    show Equiv.prodCongr (Equiv.prodCongr (Equiv.refl X) (Equiv.refl Y)) eW =
      Equiv.prodCongr (Equiv.refl (X × Y)) eW from by ext ⟨⟨_, _⟩, _⟩ <;> rfl] at h1

/-- Admissibility is preserved under swapping coordinates `X` and `Y`. -/
theorem isAdmissibleAux_map_swap [Fintype X] [Fintype Y] (p : PMF (X × Y))
    (P : PMF ((X × Y) × W)) : IsAdmissibleAux (p.map Prod.swap)
      (P.map (Equiv.prodCongr (Equiv.prodComm X Y) (Equiv.refl W))) ↔ IsAdmissibleAux p P := by
  let e := Equiv.prodCongr (Equiv.prodComm X Y) (Equiv.refl W)
  change IsAdmissibleAux (p.map (Equiv.prodComm X Y)) (P.map e) ↔ IsAdmissibleAux p P
  have hsnd : (P.map e).map Prod.snd = P.map Prod.snd := by
    rw [PMF.map_comp, show Prod.snd ∘ ⇑e = Prod.snd from funext fun ⟨_, _⟩ ↦ rfl]
  rw [isAdmissibleAux_iff_forall, isAdmissibleAux_iff_forall]; refine and_congr ?_ ?_
  · rw [show (P.map e).map Prod.fst = (P.map Prod.fst).map (Equiv.prodComm X Y) from by
      rw [PMF.map_comp, PMF.map_comp]; rfl]
    exact ⟨fun h ↦ pmf_map_equiv_inj (Equiv.prodComm X Y) h, fun h ↦ by rw [h]⟩
  · simp only [hsnd, show ∀ y x w, P.map e ((y, x), w) = P ((x, y), w) from
      fun y x w ↦ pmf_map_equiv_apply P e ((y, x), w)]
    exact ⟨fun h x y w ↦ by rw [mul_comm (∑ y' : Y, _)]; exact h y x w,
      fun h y x w ↦ by rw [mul_comm (∑ x' : X, _)]; exact h x y w⟩

/-- First-coordinate canonical auxiliary $W = X$ with joint law `(X, Y, X)` for `p`. -/
def fstProjAux (p : PMF (X × Y)) : PMF ((X × Y) × X) := p.map fun xy ↦ (xy, xy.1)

/-- Definitional unfolding of `fstProjAux`. -/
lemma fstProjAux_def (p : PMF (X × Y)) :
    fstProjAux p = p.map fun xy ↦ (xy, xy.1) := by rw [fstProjAux]

/-- Pointwise evaluation of `fstProjAux`. -/
@[simp, grind =] lemma fstProjAux_apply [DecidableEq X] (p : PMF (X × Y)) (x x' : X) (y : Y) :
    fstProjAux p ((x, y), x') = if x = x' then p (x, y) else 0 := by
  rw [fstProjAux_def, PMF.map_apply, tsum_eq_single (x, y)]
  · by_cases h : x = x' <;> simp [h, Ne.symm]
  · intro xy hne
    simp [show ((x, y), x') ≠ (xy, xy.1) from fun h ↦ hne (congrArg Prod.fst h).symm]

/-- The `(X, Y)` marginal of `fstProjAux p` equals `p`. -/
@[simp, grind =] lemma fstProjAux_map_fst (p : PMF (X × Y)) :
    (fstProjAux p).map Prod.fst = p := by
  rw [fstProjAux_def, PMF.map_comp]; exact pmf_map_eq_self p fun _ ↦ rfl

/-- The `W = X` marginal of `fstProjAux p` equals `p.map Prod.fst`. -/
@[simp, grind =] lemma fstProjAux_map_snd (p : PMF (X × Y)) :
    (fstProjAux p).map Prod.snd = p.map Prod.fst := by rw [fstProjAux_def, PMF.map_comp]; rfl

/-- `fstProjAux p` is an admissible auxiliary for `p`. -/
theorem isAdmissibleAux_fstProjAux [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    IsAdmissibleAux p (fstProjAux p) := by
  let _ := Classical.decEq X; rw [isAdmissibleAux_iff_forall]
  refine ⟨fstProjAux_map_fst p, fun x y w ↦ ?_⟩
  rw [fstProjAux_map_snd, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
  by_cases hxw : x = w
  · subst hxw; simp [fstProjAux_apply, apply_ite ENNReal.toReal, Finset.sum_ite_eq', mul_comm]
  · simp [fstProjAux_apply, hxw]

/-- Joint mutual information of `fstProjAux p` equals $H_2(p_X)$. -/
theorem pmfJointMutualInfoBase2_fstProjAux [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfJointMutualInfoBase2 (fstProjAux p) = pmfShannonEntropyBase2 (p.map Prod.fst) := by
  rw [pmfJointMutualInfoBase2_eq_add_sub, fstProjAux_map_fst, fstProjAux_map_snd, fstProjAux_def,
    pmfShannonEntropyBase2_map_of_injective p fun _ _ h ↦ congrArg Prod.fst h]; ring

/-- Auxiliary entropy of `fstProjAux p` equals $H_2(p_X)$. -/
theorem pmfShannonEntropyBase2_snd_fstProjAux [Fintype X] (p : PMF (X × Y)) :
    pmfShannonEntropyBase2 ((fstProjAux p).map Prod.snd) =
      pmfShannonEntropyBase2 (p.map Prod.fst) := by rw [fstProjAux_map_snd]

/-- Second-coordinate canonical auxiliary $W = Y$ with joint law `(X, Y, Y)` for `p`. -/
def sndProjAux (p : PMF (X × Y)) : PMF ((X × Y) × Y) := p.map fun xy ↦ (xy, xy.2)

/-- Definitional unfolding of `sndProjAux`. -/
lemma sndProjAux_def (p : PMF (X × Y)) :
    sndProjAux p = p.map fun xy ↦ (xy, xy.2) := by rw [sndProjAux]

/-- Pointwise evaluation of `sndProjAux`. -/
@[simp, grind =] lemma sndProjAux_apply [DecidableEq Y] (p : PMF (X × Y)) (x : X) (y y' : Y) :
    sndProjAux p ((x, y), y') = if y = y' then p (x, y) else 0 := by
  rw [sndProjAux_def, PMF.map_apply, tsum_eq_single (x, y)]
  · by_cases h : y = y' <;> simp [h, Ne.symm]
  · intro xy hne
    simp [show ((x, y), y') ≠ (xy, xy.2) from fun h ↦ hne (congrArg Prod.fst h).symm]

/-- The `(X, Y)` marginal of `sndProjAux p` equals `p`. -/
@[simp, grind =] lemma sndProjAux_map_fst (p : PMF (X × Y)) :
    (sndProjAux p).map Prod.fst = p := by
  rw [sndProjAux_def, PMF.map_comp]; exact pmf_map_eq_self p fun _ ↦ rfl

/-- The `W = Y` marginal of `sndProjAux p` equals `p.map Prod.snd`. -/
@[simp, grind =] lemma sndProjAux_map_snd (p : PMF (X × Y)) :
    (sndProjAux p).map Prod.snd = p.map Prod.snd := by rw [sndProjAux_def, PMF.map_comp]; rfl

/-- `sndProjAux p` is an admissible auxiliary for `p`. -/
theorem isAdmissibleAux_sndProjAux [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    IsAdmissibleAux p (sndProjAux p) := by
  let _ := Classical.decEq Y
  rw [isAdmissibleAux_iff_forall]; refine ⟨sndProjAux_map_fst p, fun x y w ↦ ?_⟩
  rw [sndProjAux_map_snd, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
  by_cases hyw : y = w
  · subst hyw; simp [sndProjAux_apply, apply_ite ENNReal.toReal, Finset.sum_ite_eq']
  · simp [sndProjAux_apply, hyw]

/-- Joint mutual information of `sndProjAux p` equals $H_2(p_Y)$. -/
theorem pmfJointMutualInfoBase2_sndProjAux [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfJointMutualInfoBase2 (sndProjAux p) = pmfShannonEntropyBase2 (p.map Prod.snd) := by
  rw [pmfJointMutualInfoBase2_eq_add_sub, sndProjAux_map_fst, sndProjAux_map_snd, sndProjAux_def,
    pmfShannonEntropyBase2_map_of_injective p fun _ _ h ↦ congrArg Prod.fst h]; ring

/-- Auxiliary entropy of `sndProjAux p` equals $H_2(p_Y)$. -/
theorem pmfShannonEntropyBase2_snd_sndProjAux [Fintype Y] (p : PMF (X × Y)) :
    pmfShannonEntropyBase2 ((sndProjAux p).map Prod.snd) =
      pmfShannonEntropyBase2 (p.map Prod.snd) := by rw [sndProjAux_map_snd]
end AdmissibleAux

/-! ### 3. Wyner's common information, exact common entropy, and basic bounds -/

section WynerCommonInfo
variable {X Y W X' Y' : Type*}
/-- Achievable set of joint mutual informations $I_2((X, Y); W)$ over `W = Fin (k + 1)`. -/
def pmfWynerCommonInfoBase2Set [Fintype X] [Fintype Y] (p : PMF (X × Y)) : Set ℝ :=
  {v | ∃ (k : ℕ) (P : PMF ((X × Y) × Fin (k + 1))),
    IsAdmissibleAux p P ∧ v = pmfJointMutualInfoBase2 P}

/-- Definitional unfolding of `pmfWynerCommonInfoBase2Set`. -/
lemma pmfWynerCommonInfoBase2Set_def [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2Set p = {v | ∃ (k : ℕ) (P : PMF ((X × Y) × Fin (k + 1))),
      IsAdmissibleAux p P ∧ v = pmfJointMutualInfoBase2 P} := by rw [pmfWynerCommonInfoBase2Set]

/-- Wyner's common information $J(p) = \inf_{X - W - Y} I_2((X, Y); W)$ in base-2 bits. -/
def pmfWynerCommonInfoBase2 [Fintype X] [Fintype Y] (p : PMF (X × Y)) : ℝ :=
  sInf (pmfWynerCommonInfoBase2Set p)

/-- Definitional unfolding of `pmfWynerCommonInfoBase2`. -/
lemma pmfWynerCommonInfoBase2_def [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 p = sInf (pmfWynerCommonInfoBase2Set p) := by
  rw [pmfWynerCommonInfoBase2]

/-- Achievable set of auxiliary entropies $H_2(W)$ over `W = Fin (k + 1)`. -/
def commonEntropySet [Fintype X] [Fintype Y] (p : PMF (X × Y)) : Set ℝ :=
  {v | ∃ (k : ℕ) (P : PMF ((X × Y) × Fin (k + 1))),
    IsAdmissibleAux p P ∧ v = pmfShannonEntropyBase2 (P.map Prod.snd)}

/-- Definitional unfolding of `commonEntropySet`. -/
lemma commonEntropySet_def [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    commonEntropySet p = {v | ∃ (k : ℕ) (P : PMF ((X × Y) × Fin (k + 1))),
      IsAdmissibleAux p P ∧ v = pmfShannonEntropyBase2 (P.map Prod.snd)} :=
  by rw [commonEntropySet]

/-- Exact common entropy $G(p) = \inf_{X - W - Y} H_2(W)$ (Kumar–Li–El Gamal 2014) in bits. -/
def commonEntropy [Fintype X] [Fintype Y] (p : PMF (X × Y)) : ℝ := sInf (commonEntropySet p)

/-- Definitional unfolding of `commonEntropy`. -/
lemma commonEntropy_def [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    commonEntropy p = sInf (commonEntropySet p) := by rw [commonEntropy]

private noncomputable def finCardEquivOfPMF {α β : Type*} [Fintype β] (P : PMF (α × β)) :
    β ≃ Fin ((Fintype.card β - 1) + 1) :=
  have _ : Nonempty β := ⟨P.support_nonempty.some.2⟩
  (Fintype.equivFin β).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)

private lemma pmfJointMutualInfoBase2_map_equiv_right [Fintype X] [Fintype Y] [Fintype W]
    [Fintype X'] (eW : W ≃ X') (P : PMF ((X × Y) × W)) :
    pmfJointMutualInfoBase2 (P.map (Equiv.prodCongr (Equiv.refl (X × Y)) eW)) =
      pmfJointMutualInfoBase2 P := by
  rw [show Equiv.prodCongr (Equiv.refl (X × Y)) eW =
    Equiv.prodCongr (Equiv.prodCongr (Equiv.refl X) (Equiv.refl Y)) eW from
      by ext ⟨⟨_, _⟩, _⟩ <;> rfl, pmfJointMutualInfoBase2_map_prodCongr]

private lemma pmfShannonEntropyBase2_snd_map_equiv_right [Fintype W] [Fintype X']
    (eW : W ≃ X') (P : PMF ((X × Y) × W)) :
    pmfShannonEntropyBase2 ((P.map (Equiv.prodCongr (Equiv.refl (X × Y)) eW)).map Prod.snd) =
      pmfShannonEntropyBase2 (P.map Prod.snd) := by
  rw [show (P.map (Equiv.prodCongr (Equiv.refl (X × Y)) eW)).map Prod.snd =
    (P.map Prod.snd).map eW from by rw [PMF.map_comp, PMF.map_comp]; rfl,
    pmfShannonEntropyBase2_map_equiv]

/-- Every finite-alphabet admissible auxiliary contributes to `pmfWynerCommonInfoBase2Set p`. -/
theorem mem_pmfWynerCommonInfoBase2Set_of_isAdmissibleAux [Fintype X] [Fintype Y] [Fintype W]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} (hP : IsAdmissibleAux p P) :
    pmfJointMutualInfoBase2 P ∈ pmfWynerCommonInfoBase2Set p :=
  ⟨Fintype.card W - 1, _, (isAdmissibleAux_map_equiv_right (finCardEquivOfPMF P) p P).2 hP,
    (pmfJointMutualInfoBase2_map_equiv_right (finCardEquivOfPMF P) P).symm⟩

/-- Every finite-alphabet admissible auxiliary contributes to `commonEntropySet p`. -/
theorem mem_commonEntropySet_of_isAdmissibleAux [Fintype X] [Fintype Y] [Fintype W]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} (hP : IsAdmissibleAux p P) :
    pmfShannonEntropyBase2 (P.map Prod.snd) ∈ commonEntropySet p :=
  ⟨Fintype.card W - 1, _, (isAdmissibleAux_map_equiv_right (finCardEquivOfPMF P) p P).2 hP,
    (pmfShannonEntropyBase2_snd_map_equiv_right (finCardEquivOfPMF P) P).symm⟩

/-- `pmfWynerCommonInfoBase2Set p` is nonempty, witnessed by `fstProjAux p`. -/
theorem nonempty_pmfWynerCommonInfoBase2Set [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    (pmfWynerCommonInfoBase2Set p).Nonempty :=
  ⟨_, mem_pmfWynerCommonInfoBase2Set_of_isAdmissibleAux (isAdmissibleAux_fstProjAux p)⟩

/-- `pmfWynerCommonInfoBase2Set p` is bounded below by `0`. -/
theorem bddBelow_pmfWynerCommonInfoBase2Set [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    BddBelow (pmfWynerCommonInfoBase2Set p) :=
  ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ pmfJointMutualInfoBase2_nonneg _⟩

/-- `commonEntropySet p` is nonempty, witnessed by `fstProjAux p`. -/
theorem nonempty_commonEntropySet [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    (commonEntropySet p).Nonempty :=
  ⟨_, mem_commonEntropySet_of_isAdmissibleAux (isAdmissibleAux_fstProjAux p)⟩

/-- `commonEntropySet p` is bounded below by `0`. -/
theorem bddBelow_commonEntropySet [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    BddBelow (commonEntropySet p) :=
  ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ pmfShannonEntropyBase2_nonneg _⟩

/-- Upper bound on `pmfWynerCommonInfoBase2 p` from any finite-alphabet admissible auxiliary. -/
theorem pmfWynerCommonInfoBase2_le_of_isAdmissibleAux [Fintype X] [Fintype Y] [Fintype W]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} (hP : IsAdmissibleAux p P) :
    pmfWynerCommonInfoBase2 p ≤ pmfJointMutualInfoBase2 P :=
  csInf_le (bddBelow_pmfWynerCommonInfoBase2Set p)
    (mem_pmfWynerCommonInfoBase2Set_of_isAdmissibleAux hP)

/-- Upper bound on `commonEntropy p` from any finite-alphabet admissible auxiliary. -/
theorem commonEntropy_le_of_isAdmissibleAux [Fintype X] [Fintype Y] [Fintype W]
    {p : PMF (X × Y)} {P : PMF ((X × Y) × W)} (hP : IsAdmissibleAux p P) :
    commonEntropy p ≤ pmfShannonEntropyBase2 (P.map Prod.snd) :=
  csInf_le (bddBelow_commonEntropySet p) (mem_commonEntropySet_of_isAdmissibleAux hP)

/-- Lower bound principle for `pmfWynerCommonInfoBase2 p` over `Fin (k + 1)`. -/
theorem le_pmfWynerCommonInfoBase2_of_forall [Fintype X] [Fintype Y] {p : PMF (X × Y)} {c : ℝ}
    (h : ∀ (k : ℕ) (P : PMF ((X × Y) × Fin (k + 1))),
      IsAdmissibleAux p P → c ≤ pmfJointMutualInfoBase2 P) : c ≤ pmfWynerCommonInfoBase2 p := by
  rw [pmfWynerCommonInfoBase2_def]
  exact le_csInf (nonempty_pmfWynerCommonInfoBase2Set p) fun _ ⟨_, _, hP, hv⟩ ↦ hv ▸ h _ _ hP

/-- Universal lower bound principle for `pmfWynerCommonInfoBase2 p` over finite types in any
universe. -/
theorem le_pmfWynerCommonInfoBase2_of_forall_type.{u, v, w} {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] {p : PMF (X × Y)} {c : ℝ}
    (h : ∀ {W : Type w} [Fintype W] (P : PMF ((X × Y) × W)),
      IsAdmissibleAux p P → c ≤ pmfJointMutualInfoBase2 P) : c ≤ pmfWynerCommonInfoBase2 p :=
  le_pmfWynerCommonInfoBase2_of_forall fun _ P hP ↦
    (h _ ((isAdmissibleAux_map_equiv_right Equiv.ulift.symm p P).2 hP)).trans_eq
      (pmfJointMutualInfoBase2_map_equiv_right Equiv.ulift.symm P)

/-- Lower bound principle for `commonEntropy p` over `Fin (k + 1)`. -/
theorem le_commonEntropy_of_forall [Fintype X] [Fintype Y] {p : PMF (X × Y)} {c : ℝ}
    (h : ∀ (k : ℕ) (P : PMF ((X × Y) × Fin (k + 1))),
      IsAdmissibleAux p P → c ≤ pmfShannonEntropyBase2 (P.map Prod.snd)) :
    c ≤ commonEntropy p := by
  rw [commonEntropy_def]
  exact le_csInf (nonempty_commonEntropySet p) fun _ ⟨_, _, hP, hv⟩ ↦ hv ▸ h _ _ hP

/-- Universal lower bound principle for `commonEntropy p` over finite types in any universe. -/
theorem le_commonEntropy_of_forall_type.{u, v, w} {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] {p : PMF (X × Y)} {c : ℝ}
    (h : ∀ {W : Type w} [Fintype W] (P : PMF ((X × Y) × W)),
      IsAdmissibleAux p P → c ≤ pmfShannonEntropyBase2 (P.map Prod.snd)) :
    c ≤ commonEntropy p :=
  le_commonEntropy_of_forall fun _ P hP ↦
    (h _ ((isAdmissibleAux_map_equiv_right Equiv.ulift.symm p P).2 hP)).trans_eq
      (pmfShannonEntropyBase2_snd_map_equiv_right Equiv.ulift.symm P)

/-- Wyner's common information is nonnegative. -/
theorem pmfWynerCommonInfoBase2_nonneg [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    0 ≤ pmfWynerCommonInfoBase2 p :=
  le_pmfWynerCommonInfoBase2_of_forall fun _ P _ ↦ pmfJointMutualInfoBase2_nonneg P

/-- Exact common entropy is nonnegative. -/
theorem commonEntropy_nonneg [Fintype X] [Fintype Y] (p : PMF (X × Y)) : 0 ≤ commonEntropy p :=
  le_commonEntropy_of_forall fun _ _ _ ↦ pmfShannonEntropyBase2_nonneg _

/-- Wyner's common information never exceeds exact common entropy: $J(p) \le G(p)$. -/
theorem pmfWynerCommonInfoBase2_le_commonEntropy [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 p ≤ commonEntropy p :=
  le_commonEntropy_of_forall fun _ P hP ↦
    (pmfWynerCommonInfoBase2_le_of_isAdmissibleAux hP).trans
      (pmfJointMutualInfoBase2_le_entropy_snd P)

private lemma condEntropyRVReal_le_of_cmi_zero {Ω X Y Z : Type*} [Fintype X] [Fintype Y]
    [Fintype Z] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → X}
    {V : Ω → Y} {W : Ω → Z} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    (hW : AEMeasurable W μ) (hc : condMutualInfoRVReal U V W μ = 0) :
    condEntropyRVReal U W μ ≤ condEntropyRVReal U V μ := by
  have hsub := condMutualInfoRVReal_eq_cond_sub hU hV hW
  have hswap : condEntropyRVReal U (fun ω ↦ (V ω, W ω)) μ =
      condEntropyRVReal U (fun ω ↦ (W ω, V ω)) μ := by
    change condEntropyRVReal U (MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, V ω)) μ = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU (hW.prodMk hV)
  linarith [condEntropyRVReal_prod_right_le hU hW hV]

/-- Wyner's mutual-information lower bound: $I_2(X; Y) \le I_2((X, Y); W)$. -/
theorem pmfMutualInfoBase2_le_pmfJointMutualInfoBase2_of_isAdmissibleAux
    [Fintype X] [Fintype Y] [Fintype W] {p : PMF (X × Y)} {P : PMF ((X × Y) × W)}
    (hP : IsAdmissibleAux p P) : pmfMutualInfoBase2 p ≤ pmfJointMutualInfoBase2 P := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace W := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass W := ⟨fun _ ↦ trivial⟩
  let μ := P.toMeasure
  let U : (X × Y) × W → X := fun z ↦ z.1.1; let V : (X × Y) × W → Y := fun z ↦ z.1.2
  have hU : AEMeasurable U μ := (measurable_fst.comp measurable_fst).aemeasurable
  have hV : AEMeasurable V μ := (measurable_snd.comp measurable_fst).aemeasurable
  have hZ : AEMeasurable (Prod.snd : (X × Y) × W → W) μ := measurable_snd.aemeasurable
  have hcmi : condMutualInfoRVReal U V Prod.snd μ = 0 :=
    (isAdmissibleAux_iff_condMutualInfoRVReal_eq_zero.1 hP).2
  have hI_XY : (mutualInfo p.toMeasure).toReal =
      shannonEntropyReal p.toMeasure - condEntropyRVReal U V μ - condEntropyRVReal V U μ := by
    have hmap : (μ.map fun ω ↦ (U ω, V ω)) = p.toMeasure := by
      rw [show (fun ω : (X × Y) × W ↦ (U ω, V ω)) = Prod.fst from rfl,
        PMF.toMeasure_map Prod.fst P measurable_fst, (isAdmissibleAux_iff.1 hP).1]
    rw [toReal_mutualInfo_eq p.toMeasure, ← hmap, Measure.fst_map_prodMk₀ hU hV,
      Measure.snd_map_prodMk₀ hU hV]
    have h1 := shannonEntropyRVReal_prod_eq_right hU hV
    have h2 := shannonEntropyRVReal_prod_eq_left hU hV
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def] at h1 h2; linarith
  have hcond_joint :
      condEntropyReal μ = condEntropyRVReal U Prod.snd μ + condEntropyRVReal V Prod.snd μ := by
    have hdef := condMutualInfoRVReal_def U V Prod.snd μ
    have hUVZ : condEntropyRVReal (fun ω ↦ (U ω, V ω)) Prod.snd μ = condEntropyReal μ := by
      rw [condEntropyRVReal_def, show (fun ω : (X × Y) × W ↦ ((U ω, V ω), ω.2)) = id from rfl,
        Measure.map_id]
    linarith
  have hUZ := condEntropyRVReal_le_of_cmi_zero hU hV hZ hcmi
  have hVZ :=
    condEntropyRVReal_le_of_cmi_zero hV hU hZ (condMutualInfoRVReal_comm hU hV hZ ▸ hcmi)
  rw [pmfMutualInfoBase2_eq_inv_log_two_mul_mutualInfo, pmfJointMutualInfoBase2_def,
    pmfShannonEntropyBase2_eq_inv_log_two_mul_shannonEntropyReal, (isAdmissibleAux_iff.1 hP).1,
    condEntropyBase2Joint_eq_inv_log_two_mul_condEntropyReal, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)

/-- Wyner's fundamental mutual-information lower bound: $I_2(X; Y) \le J(p)$. -/
theorem pmfMutualInfoBase2_le_pmfWynerCommonInfoBase2 [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfMutualInfoBase2 p ≤ pmfWynerCommonInfoBase2 p :=
  le_pmfWynerCommonInfoBase2_of_forall fun _ _ hP ↦
    pmfMutualInfoBase2_le_pmfJointMutualInfoBase2_of_isAdmissibleAux hP

/-- Exact common entropy is at most the first marginal entropy $H_2(X)$. -/
theorem commonEntropy_le_entropy_fst [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    commonEntropy p ≤ pmfShannonEntropyBase2 (p.map Prod.fst) :=
  (commonEntropy_le_of_isAdmissibleAux (isAdmissibleAux_fstProjAux p)).trans_eq
    (pmfShannonEntropyBase2_snd_fstProjAux p)

/-- Exact common entropy is at most the second marginal entropy $H_2(Y)$. -/
theorem commonEntropy_le_entropy_snd [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    commonEntropy p ≤ pmfShannonEntropyBase2 (p.map Prod.snd) :=
  (commonEntropy_le_of_isAdmissibleAux (isAdmissibleAux_sndProjAux p)).trans_eq
    (pmfShannonEntropyBase2_snd_sndProjAux p)

/-- Exact common entropy is at most $\min(H_2(X), H_2(Y))$. -/
theorem commonEntropy_le_min_entropy [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    commonEntropy p ≤
      min (pmfShannonEntropyBase2 (p.map Prod.fst)) (pmfShannonEntropyBase2 (p.map Prod.snd)) :=
  le_min (commonEntropy_le_entropy_fst p) (commonEntropy_le_entropy_snd p)

/-- Wyner's common information is at most the first marginal entropy $H_2(X)$. -/
theorem pmfWynerCommonInfoBase2_le_entropy_fst [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 p ≤ pmfShannonEntropyBase2 (p.map Prod.fst) :=
  (pmfWynerCommonInfoBase2_le_commonEntropy p).trans (commonEntropy_le_entropy_fst p)

/-- Wyner's common information is at most the second marginal entropy $H_2(Y)$. -/
theorem pmfWynerCommonInfoBase2_le_entropy_snd [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 p ≤ pmfShannonEntropyBase2 (p.map Prod.snd) :=
  (pmfWynerCommonInfoBase2_le_commonEntropy p).trans (commonEntropy_le_entropy_snd p)

/-- Wyner's common information is at most $\min(H_2(X), H_2(Y))$. -/
theorem pmfWynerCommonInfoBase2_le_min_entropy [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 p ≤
      min (pmfShannonEntropyBase2 (p.map Prod.fst)) (pmfShannonEntropyBase2 (p.map Prod.snd)) :=
  (pmfWynerCommonInfoBase2_le_commonEntropy p).trans (commonEntropy_le_min_entropy p)
end WynerCommonInfo

/-! ### 4. Symmetry, equivalence invariance, and non-vacuity witnesses -/

section InvarianceAndWitnesses
variable {X Y X' Y' : Type*}
private lemma pmf_map_swap_swap {α β : Type*} (p : PMF (α × β)) :
    (p.map Prod.swap).map Prod.swap = p :=
  by rw [PMF.map_comp]; exact pmf_map_eq_self p fun ⟨_, _⟩ ↦ rfl

private lemma pmf_map_prodCongr_symm {α β α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (p : PMF (α × β)) : (p.map (Equiv.prodCongr e₁ e₂)).map (Equiv.prodCongr e₁.symm e₂.symm) =
      p := by rw [PMF.map_comp]; exact pmf_map_eq_self p fun ⟨_, _⟩ ↦ by simp

private lemma pmfWynerCommonInfoBase2_map_swap_le [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 (p.map Prod.swap) ≤ pmfWynerCommonInfoBase2 p :=
  le_pmfWynerCommonInfoBase2_of_forall fun k P hP ↦ (pmfWynerCommonInfoBase2_le_of_isAdmissibleAux
    ((isAdmissibleAux_map_swap p P).2 hP)).trans_eq (by
      simpa [pmfJointMutualInfoBase2_eq_pmfMutualInfoBase2] using
        pmfMutualInfoBase2_map_prodCongr (Equiv.prodComm X Y) (Equiv.refl (Fin (k + 1))) P)

/-- Symmetry of Wyner's common information under swap: $J(p_{\mathrm{swap}}) = J(p)$. -/
theorem pmfWynerCommonInfoBase2_map_swap [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 (p.map Prod.swap) = pmfWynerCommonInfoBase2 p :=
  le_antisymm (pmfWynerCommonInfoBase2_map_swap_le p)
    (by simpa only [pmf_map_swap_swap p] using
      pmfWynerCommonInfoBase2_map_swap_le (p.map Prod.swap))

private lemma commonEntropy_map_swap_le [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    commonEntropy (p.map Prod.swap) ≤ commonEntropy p :=
  le_commonEntropy_of_forall fun k P hP ↦ (commonEntropy_le_of_isAdmissibleAux
    ((isAdmissibleAux_map_swap p P).2 hP)).trans_eq (congrArg pmfShannonEntropyBase2 (by
      rw [PMF.map_comp]; exact congrArg (PMF.map · P) (funext fun ⟨_, _⟩ ↦ rfl)))

/-- Symmetry of exact common entropy under swap: $G(p_{\mathrm{swap}}) = G(p)$. -/
theorem commonEntropy_map_swap [Fintype X] [Fintype Y] (p : PMF (X × Y)) :
    commonEntropy (p.map Prod.swap) = commonEntropy p :=
  le_antisymm (commonEntropy_map_swap_le p)
    (by simpa only [pmf_map_swap_swap p] using commonEntropy_map_swap_le (p.map Prod.swap))

private lemma pmfWynerCommonInfoBase2_map_prodCongr_le
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 (p.map (Equiv.prodCongr eX eY)) ≤ pmfWynerCommonInfoBase2 p :=
  le_pmfWynerCommonInfoBase2_of_forall fun k P hP ↦ (pmfWynerCommonInfoBase2_le_of_isAdmissibleAux
    ((isAdmissibleAux_map_prodCongr eX eY (Equiv.refl (Fin (k + 1))) p P).2 hP)).trans_eq
    (pmfJointMutualInfoBase2_map_prodCongr eX eY (Equiv.refl (Fin (k + 1))) P)

/-- Invariance of Wyner's common information under product bijections. -/
theorem pmfWynerCommonInfoBase2_map_prodCongr [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (p : PMF (X × Y)) :
    pmfWynerCommonInfoBase2 (p.map (Equiv.prodCongr eX eY)) = pmfWynerCommonInfoBase2 p :=
  le_antisymm (pmfWynerCommonInfoBase2_map_prodCongr_le eX eY p) (by
    simpa only [pmf_map_prodCongr_symm eX eY p] using
      pmfWynerCommonInfoBase2_map_prodCongr_le eX.symm eY.symm (p.map (Equiv.prodCongr eX eY)))

private lemma commonEntropy_map_prodCongr_le [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (p : PMF (X × Y)) :
    commonEntropy (p.map (Equiv.prodCongr eX eY)) ≤ commonEntropy p :=
  le_commonEntropy_of_forall fun k P hP ↦ (commonEntropy_le_of_isAdmissibleAux
    ((isAdmissibleAux_map_prodCongr eX eY (Equiv.refl (Fin (k + 1))) p P).2 hP)).trans_eq
    (congrArg pmfShannonEntropyBase2 (by
      rw [PMF.map_comp]; exact congrArg (PMF.map · P) (funext fun ⟨_, _⟩ ↦ rfl)))

/-- Invariance of exact common entropy under product bijections. -/
theorem commonEntropy_map_prodCongr [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (p : PMF (X × Y)) :
    commonEntropy (p.map (Equiv.prodCongr eX eY)) = commonEntropy p :=
  le_antisymm (commonEntropy_map_prodCongr_le eX eY p) (by
    simpa only [pmf_map_prodCongr_symm eX eY p] using
      commonEntropy_map_prodCongr_le eX.symm eY.symm (p.map (Equiv.prodCongr eX eY)))

/-- Exact common entropy vanishes on any independent product: $G(p_X \otimes p_Y) = 0$. -/
theorem commonEntropy_prod [Fintype X] [Fintype Y] (pX : PMF X) (pY : PMF Y) :
    commonEntropy (pX.prod pY) = 0 := by
  let P : PMF ((X × Y) × Unit) := (pX.prod pY).map fun xy ↦ (xy, ())
  have hsnd : P.map Prod.snd = PMF.pure () := by
    ext ⟨⟩; rw [PMF.pure_apply, PMF.map_apply]; simp only [↓reduceIte]; exact P.tsum_coe
  have happly : ∀ x y, P ((x, y), ()) = pX x * pY y := fun x y ↦ by
    rw [PMF.map_apply, tsum_eq_single (x, y)] <;>
      [simp [PMF.prod_apply]; (intro xy h; simp [h.symm])]
  have hP : IsAdmissibleAux (pX.prod pY) P := by
    rw [isAdmissibleAux_iff_forall]
    refine ⟨by rw [PMF.map_comp]; exact pmf_map_eq_self _ fun _ ↦ rfl, fun x y ⟨⟩ ↦ ?_⟩
    rw [hsnd, PMF.pure_apply]
    simp [happly, ← Finset.mul_sum, ← Finset.sum_mul, pX.sum_toReal_eq_one, pY.sum_toReal_eq_one]
  exact le_antisymm ((commonEntropy_le_of_isAdmissibleAux hP).trans_eq
    (by rw [hsnd, pmfShannonEntropyBase2_pure])) (commonEntropy_nonneg _)

/-- Wyner's common information vanishes on any independent product: $J(p_X \otimes p_Y) = 0$. -/
theorem pmfWynerCommonInfoBase2_prod [Fintype X] [Fintype Y] (pX : PMF X) (pY : PMF Y) :
    pmfWynerCommonInfoBase2 (pX.prod pY) = 0 :=
  le_antisymm ((pmfWynerCommonInfoBase2_le_commonEntropy _).trans_eq (commonEntropy_prod pX pY))
    (pmfWynerCommonInfoBase2_nonneg _)

/-- **Binary non-vacuity and separation benchmark**: on `Bool × Bool`, the fair independent
product attains $H_2(X) = H_2(Y) = 1$ and $J(p) = G(p) = 0$, whereas the fair diagonal
distribution attains $H_2(X) = H_2(Y) = 1$ and $J(p) = G(p) = 1$. -/
theorem exists_bool_pmfWynerCommonInfoBase2_zero_and_one :
    (∃ p₀ : PMF (Bool × Bool), pmfShannonEntropyBase2 (p₀.map Prod.fst) = 1 ∧
      pmfShannonEntropyBase2 (p₀.map Prod.snd) = 1 ∧ pmfWynerCommonInfoBase2 p₀ = 0 ∧
      commonEntropy p₀ = 0) ∧
    (∃ p₁ : PMF (Bool × Bool), pmfShannonEntropyBase2 (p₁.map Prod.fst) = 1 ∧
      pmfShannonEntropyBase2 (p₁.map Prod.snd) = 1 ∧ pmfWynerCommonInfoBase2 p₁ = 1 ∧
      commonEntropy p₁ = 1) := by
  let u : PMF Bool := PMF.uniformFintype Bool
  have hu_ent : pmfShannonEntropyBase2 u = 1 := by
    simpa [Nat.pow_one] using pmfShannonEntropyBase2_uniform_two_pow (m := 1) (by decide)
  let p₀ := u.prod u; let p₁ := u.map fun b ↦ (b, b)
  have hp₁_fst : p₁.map Prod.fst = u := by rw [PMF.map_comp]; exact pmf_map_eq_self u fun _ ↦ rfl
  have hp₁_snd : p₁.map Prod.snd = u := by rw [PMF.map_comp]; exact pmf_map_eq_self u fun _ ↦ rfl
  have hp₁_ent : pmfShannonEntropyBase2 p₁ = 1 := by
    rw [pmfShannonEntropyBase2_map_of_injective u fun _ _ h ↦ congrArg Prod.fst h, hu_ent]
  have hp₁_off : ∀ {x y : Bool}, x ≠ y → p₁ (x, y) = 0 := fun {x y} hxy ↦ by
    rw [PMF.map_apply, tsum_eq_zero_iff]; intro b
    simp [show (x, y) ≠ (b, b) from fun h ↦ hxy (by cases h; rfl)]
  have hp₁_lower : ∀ (k : ℕ) (P : PMF ((Bool × Bool) × Fin (k + 1))),
      IsAdmissibleAux p₁ P → 1 ≤ pmfJointMutualInfoBase2 P := fun k P hP ↦ by
    have hP_off : ∀ x y w, x ≠ y → P ((x, y), w) = 0 := fun x y w hxy ↦
      pmf_apply_eq_zero_of_map_fst_eq_zero P ((congrArg (fun q : PMF _ ↦ q (x, y))
        (isAdmissibleAux_iff.1 hP).1).trans (hp₁_off hxy)) w
    have hcond0 : condEntropyBase2Joint P = 0 := by
      rw [condEntropyBase2Joint_def]; refine Finset.sum_eq_zero fun w _ ↦ ?_; split_ifs with hw
      · set q := (P.fiberCond Prod.snd w hw).map Prod.fst
        have hq_diag : ∀ a b : Bool, a ≠ b → q (a, b) = 0 := fun a b hab ↦ by
          rw [fiberCond_map_fst_apply, hP_off a b w hab, zero_mul]
        have hprod0 : (P ((true, true), w)).toReal * (P ((false, false), w)).toReal = 0 := by
          simpa [hP_off true false w (by decide), Fintype.sum_bool] using
            ((isAdmissibleAux_iff.1 hP).2 w hw true false).symm
        have hsum1 : q (true, true) + q (false, false) = 1 := by
          have h := q.tsum_coe; rw [tsum_fintype, Fintype.sum_prod_type] at h
          simpa [Fintype.sum_bool, hq_diag true false (by decide),
            hq_diag false true (by decide)] using h
        have hpure : ∀ a b : Bool, a ≠ b → (P ((a, a), w)).toReal = 0 → q = PMF.pure (b, b) :=
          fun a b hab ha ↦ pmf_eq_pure_of_apply_eq_one <| by
            have hqa : q (a, a) = 0 := by
              rw [fiberCond_map_fst_apply, ((ENNReal.toReal_eq_zero_iff _).1 ha).resolve_right
                (P.apply_ne_top _), zero_mul]
            cases a <;> cases b <;> simp_all
        rcases mul_eq_zero.1 hprod0 with h | h <;>
          [simp [hpure true false (by decide) h]; simp [hpure false true (by decide) h]]
      · rfl
    rw [pmfJointMutualInfoBase2_eq_sub_condEntropyBase2Joint (isAdmissibleAux_iff.1 hP).1,
      hp₁_ent, hcond0, sub_zero]
  have hJ1 : pmfWynerCommonInfoBase2 p₁ = 1 :=
    le_antisymm ((pmfWynerCommonInfoBase2_le_entropy_fst p₁).trans_eq (by rw [hp₁_fst, hu_ent]))
      (le_pmfWynerCommonInfoBase2_of_forall hp₁_lower)
  have hG1 : commonEntropy p₁ = 1 :=
    le_antisymm ((commonEntropy_le_entropy_fst p₁).trans_eq (by rw [hp₁_fst, hu_ent]))
      (hJ1 ▸ pmfWynerCommonInfoBase2_le_commonEntropy p₁)
  have hu_sum : u true + u false = 1 := by simpa [Fintype.sum_bool] using u.tsum_coe
  refine ⟨⟨p₀, ?_, ?_, pmfWynerCommonInfoBase2_prod u u, commonEntropy_prod u u⟩,
    ⟨p₁, by rw [hp₁_fst, hu_ent], by rw [hp₁_snd, hu_ent], hJ1, hG1⟩⟩
  · rw [(PMF.map_fst_eq_iff p₀ u).2 fun x ↦ by
      simp [p₀, tsum_fintype, PMF.prod_apply, ← mul_add, hu_sum], hu_ent]
  · rw [(PMF.map_snd_eq_iff p₀ u).2 fun y ↦ by
      simp [p₀, tsum_fintype, PMF.prod_apply, ← add_mul, hu_sum], hu_ent]
end InvarianceAndWitnesses
end PaperLib.InformationTheory
end
