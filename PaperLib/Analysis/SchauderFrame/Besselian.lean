module

public import PaperLib.Analysis.SchauderFrame.Basic
public import PaperLib.Analysis.WeakSeries.OrliczPettis

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Besselian Pairs and Besselian Schauder Frames

Theory of Besselian pairs and Besselian Schauder frames in seminormed and normed spaces,
bridging to Orlicz's 1929 theorem (`PaperLib.Analysis.WeakSeries.OrliczPettis`) in weakly
sequentially complete spaces without requiring completeness or separability of the ambient space.

## Main declarations

* `NormedSpace.IsBesselianPairWith`: quantitative Besselian pair predicate
  `∀ x yDual, Summable (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖) ∧ ∑' n, ... ≤ A * ‖x‖ * ‖yDual‖`
  (explicitly guarding `Summable` against totalized `tsum = 0` defaults), with `_def`, `_iff`,
  `_iff_norm_mul`, `_iff_norm_apply_smul`, `.mono`, `.nonneg`, `.add_perturbation`,
  `.add_perturbation_split`, `.map_left`, `.comp_right`, `.map_equiv`, `.of_summable_norm_mul`,
  and `.splice_zero_left`.
* `NormedSpace.IsBesselianPair`: existential Besselian pair (`∃ A > 0, IsBesselianPairWith ... A`),
  equivalent to `∃ A ≥ 0, ...` and `∃ A, ...` via `max A 1`.
* `NormedSpace.IsBesselianSchauderFrame`: pair that is simultaneously a Schauder frame and a
  Besselian pair, with `.map_equiv`, `.splice_zero_left`, and
  `isBesselianSchauderFrame_map_symm_of_tendsto`.
* Weakly unconditionally Cauchy bridge and Orlicz's theorem (no `[CompleteSpace E]` needed):
  `IsBesselianPairWith.isWeaklyUnconditionallyCauchy_smul`,
  `IsBesselianPair.summable_smul_of_isWeaklySeqComplete`,
  `IsBesselianPair.hasSum_smul_of_isWeaklySeqComplete`,
  `IsBesselianSchauderFrame.hasSum_of_isWeaklySeqComplete`,
  `IsBesselianSchauderFrame.isUnconditionalSchauderFrame_of_isWeaklySeqComplete`.
* Bounded synthesis operator and difference bounds via Hahn--Banach:
  `NormedSpace.norm_le_of_hasSum_weak_bound`, `IsBesselianPairWith.norm_of_hasSum_le`,
  `IsBesselianPairWith.norm_tsum_le`, `NormedSpace.besselianSynthesisCLM`,
  `NormedSpace.besselianSynthesisCLM_apply`, `NormedSpace.norm_besselianSynthesisCLM_le`,
  `NormedSpace.besselianSynthesisCLM_eq_id`, `NormedSpace.norm_sub_le_of_hasSum_weak_bound`,
  `NormedSpace.norm_sub_le_of_hasSum_weak_split_bound`, `NormedSpace.norm_tsum_sub_tsum_le`,
  `NormedSpace.norm_besselianSynthesisCLM_sub_le`,
  `NormedSpace.norm_besselianSynthesisCLM_sub_id_le`.
* Non-degenerate `[Nontrivial]` positive and negative witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2`,
  `EuclideanSpace 𝕜 (Fin 2)`, constant-one pair on `ℝ`, zero pairs, and shifted `ℓ²` frames.
-/

public section

open Filter Set Topology
open scoped ENNReal ComplexConjugate

namespace NormedSpace

/-! ### Quantitative Besselian pairs -/

section BesselianPairWith

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A pair `(a, bDual)` in `E × StrongDual 𝕜 E` is a *Besselian pair with constant `A`* if for
every `x : E` and `yDual : StrongDual 𝕜 E`, the series `n ↦ ‖bDual n x‖ * ‖yDual (a n)‖` is
summable and its sum is at most `A * ‖x‖ * ‖yDual‖`. The explicit `Summable` conjunct guards
against totalized `tsum = 0` defaults on divergent series. -/
def IsBesselianPairWith (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) (A : ℝ) : Prop :=
  ∀ (x : E) (yDual : StrongDual 𝕜 E),
    Summable (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖) ∧
      (∑' n, ‖bDual n x‖ * ‖yDual (a n)‖) ≤ A * ‖x‖ * ‖yDual‖

variable {𝕜} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} {A B : ℝ}

lemma isBesselianPairWith_def :
    IsBesselianPairWith 𝕜 a bDual A ↔
      ∀ (x : E) (yDual : StrongDual 𝕜 E),
        Summable (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖) ∧
          (∑' n, ‖bDual n x‖ * ‖yDual (a n)‖) ≤ A * ‖x‖ * ‖yDual‖ :=
  Iff.rfl

@[simp, grind =]
lemma isBesselianPairWith_iff :
    IsBesselianPairWith 𝕜 a bDual A ↔
      ∀ (x : E) (yDual : StrongDual 𝕜 E),
        Summable (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖) ∧
          (∑' n, ‖bDual n x‖ * ‖yDual (a n)‖) ≤ A * ‖x‖ * ‖yDual‖ :=
  Iff.rfl

/-- Characterization of `IsBesselianPairWith` using the product norm `‖bDual n x * yDual (a n)‖`. -/
theorem isBesselianPairWith_iff_norm_mul :
    IsBesselianPairWith 𝕜 a bDual A ↔
      ∀ (x : E) (yDual : StrongDual 𝕜 E),
        Summable (fun n ↦ ‖bDual n x * yDual (a n)‖) ∧
          (∑' n, ‖bDual n x * yDual (a n)‖) ≤ A * ‖x‖ * ‖yDual‖ := by
  simp only [isBesselianPairWith_def, norm_mul]

/-- Characterization of `IsBesselianPairWith` using `‖yDual (bDual n x • a n)‖`. -/
theorem isBesselianPairWith_iff_norm_apply_smul :
    IsBesselianPairWith 𝕜 a bDual A ↔
      ∀ (x : E) (yDual : StrongDual 𝕜 E),
        Summable (fun n ↦ ‖yDual (bDual n x • a n)‖) ∧
          (∑' n, ‖yDual (bDual n x • a n)‖) ≤ A * ‖x‖ * ‖yDual‖ := by
  simp only [isBesselianPairWith_def, map_smul, smul_eq_mul, norm_mul]

lemma IsBesselianPairWith.summable (h : IsBesselianPairWith 𝕜 a bDual A)
    (x : E) (yDual : StrongDual 𝕜 E) :
    Summable (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖) :=
  (h x yDual).1

lemma IsBesselianPairWith.tsum_le (h : IsBesselianPairWith 𝕜 a bDual A)
    (x : E) (yDual : StrongDual 𝕜 E) :
    (∑' n, ‖bDual n x‖ * ‖yDual (a n)‖) ≤ A * ‖x‖ * ‖yDual‖ :=
  (h x yDual).2

lemma IsBesselianPairWith.summable_apply_smul (h : IsBesselianPairWith 𝕜 a bDual A)
    (x : E) (yDual : StrongDual 𝕜 E) :
    Summable (fun n ↦ ‖yDual (bDual n x • a n)‖) :=
  (isBesselianPairWith_iff_norm_apply_smul.mp h x yDual).1

lemma IsBesselianPairWith.tsum_norm_apply_smul_le (h : IsBesselianPairWith 𝕜 a bDual A)
    (x : E) (yDual : StrongDual 𝕜 E) :
    (∑' n, ‖yDual (bDual n x • a n)‖) ≤ A * ‖x‖ * ‖yDual‖ :=
  (isBesselianPairWith_iff_norm_apply_smul.mp h x yDual).2

/-- Monotonicity of the Besselian constant. -/
theorem IsBesselianPairWith.mono (h : IsBesselianPairWith 𝕜 a bDual A) (hAB : A ≤ B) :
    IsBesselianPairWith 𝕜 a bDual B := fun x yDual ↦
  ⟨(h x yDual).1, (h x yDual).2.trans <| by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hAB (mul_nonneg (norm_nonneg x) (norm_nonneg yDual))⟩

/-- A zero left sequence gives a Besselian pair for every nonnegative constant. -/
theorem isBesselianPairWith_zero_left (bDual : ℕ → StrongDual 𝕜 E) (hA : 0 ≤ A) :
    IsBesselianPairWith 𝕜 (0 : ℕ → E) bDual A := fun x yDual ↦ by
  simp only [Pi.zero_apply, map_zero, norm_zero, mul_zero]
  exact ⟨summable_zero, by
    rw [tsum_zero]; exact mul_nonneg (mul_nonneg hA (norm_nonneg x)) (norm_nonneg yDual)⟩

/-- A zero dual sequence gives a Besselian pair for every nonnegative constant. -/
theorem isBesselianPairWith_zero_right (a : ℕ → E) (hA : 0 ≤ A) :
    IsBesselianPairWith 𝕜 a (0 : ℕ → StrongDual 𝕜 E) A := fun x yDual ↦ by
  simp only [Pi.zero_apply, zero_apply, norm_zero, zero_mul]
  exact ⟨summable_zero, by
    rw [tsum_zero]; exact mul_nonneg (mul_nonneg hA (norm_nonneg x)) (norm_nonneg yDual)⟩

/-- If there exist a vector and a dual functional of positive norm, every Besselian constant is
nonnegative. -/
theorem IsBesselianPairWith.nonneg_of_norm_pos (h : IsBesselianPairWith 𝕜 a bDual A)
    {x : E} {yDual : StrongDual 𝕜 E} (hx : 0 < ‖x‖) (hy : 0 < ‖yDual‖) : 0 ≤ A := by
  have htsum : 0 ≤ ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖ :=
    tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : 0 ≤ A * (‖x‖ * ‖yDual‖) := by
    simpa only [mul_assoc] using htsum.trans (h.tsum_le x yDual)
  exact nonneg_of_mul_nonneg_left hle (mul_pos hx hy)

private lemma apply_smul_sub_apply_smul (yDual : StrongDual 𝕜 E) (x u v : E)
    (f g : StrongDual 𝕜 E) :
    yDual (f x • u - g x • v) = f x * yDual (u - v) + (f - g) x * yDual v := by
  simp only [map_sub, map_smul, smul_eq_mul, sub_apply]
  ring

/-- Triangle-inequality stability of Besselian pairs under a weak-absolute perturbation. -/
theorem IsBesselianPairWith.add_perturbation (h : IsBesselianPairWith 𝕜 a bDual A)
    {xSeq : ℕ → E} {yDualSeq : ℕ → StrongDual 𝕜 E} {α : ℝ}
    (hdiff : ∀ (x : E) (yDual : StrongDual 𝕜 E),
      Summable (fun n ↦ ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) ∧
        (∑' n, ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) ≤ α * ‖x‖ * ‖yDual‖) :
    IsBesselianPairWith 𝕜 xSeq yDualSeq (A + α) := by
  rw [isBesselianPairWith_iff_norm_apply_smul]
  intro x yDual
  have hbase := h.summable_apply_smul x yDual
  have hpert := (hdiff x yDual).1
  have hpt (n : ℕ) : ‖yDual (yDualSeq n x • xSeq n)‖ ≤
      ‖yDual (bDual n x • a n)‖ + ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖ := by
    have heq : yDual (yDualSeq n x • xSeq n) =
        yDual (bDual n x • a n) + yDual (yDualSeq n x • xSeq n - bDual n x • a n) := by
      rw [map_sub]; abel
    rw [heq]; exact norm_add_le _ _
  have hsum : Summable (fun n ↦ ‖yDual (yDualSeq n x • xSeq n)‖) :=
    (hbase.add hpert).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  refine ⟨hsum, ?_⟩
  calc ∑' n, ‖yDual (yDualSeq n x • xSeq n)‖
      ≤ ∑' n, (‖yDual (bDual n x • a n)‖ +
          ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) :=
        hsum.tsum_le_tsum hpt (hbase.add hpert)
    _ = (∑' n, ‖yDual (bDual n x • a n)‖) +
          (∑' n, ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) := hbase.tsum_add hpert
    _ ≤ A * ‖x‖ * ‖yDual‖ + α * ‖x‖ * ‖yDual‖ :=
        add_le_add (h.tsum_norm_apply_smul_le x yDual) (hdiff x yDual).2
    _ = (A + α) * ‖x‖ * ‖yDual‖ := by ring

/-- Split-form perturbation stability directly matching the bilinear expansion
`yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)`. -/
theorem IsBesselianPairWith.add_perturbation_split (h : IsBesselianPairWith 𝕜 a bDual A)
    {xSeq : ℕ → E} {yDualSeq : ℕ → StrongDual 𝕜 E} {α : ℝ}
    (hdiff : ∀ (x : E) (yDual : StrongDual 𝕜 E),
      Summable (fun n ↦
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ∧
        (∑' n,
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ≤
          α * ‖x‖ * ‖yDual‖) :
    IsBesselianPairWith 𝕜 xSeq yDualSeq (A + α) :=
  h.add_perturbation fun x yDual ↦ by
    simpa only [apply_smul_sub_apply_smul] using hdiff x yDual

/-- Post-composing the primal sequence with a continuous linear operator `T : E →L[𝕜] E`
scales the Besselian constant by `‖T‖`. -/
theorem IsBesselianPairWith.map_left (h : IsBesselianPairWith 𝕜 a bDual A) (hA : 0 ≤ A)
    (T : E →L[𝕜] E) :
    IsBesselianPairWith 𝕜 (fun n ↦ T (a n)) bDual (A * ‖T‖) := fun x yDual ↦ by
  refine ⟨h.summable x (yDual.comp T), ?_⟩
  calc ∑' n, ‖bDual n x‖ * ‖yDual (T (a n))‖
      ≤ A * ‖x‖ * ‖yDual.comp T‖ := h.tsum_le x (yDual.comp T)
    _ ≤ A * ‖x‖ * (‖yDual‖ * ‖T‖) := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le yDual T) (mul_nonneg hA (norm_nonneg x))
    _ = A * ‖T‖ * ‖x‖ * ‖yDual‖ := by ring

/-- Pre-composing the dual sequence with a continuous linear operator `T : E →L[𝕜] E`
scales the Besselian constant by `‖T‖`. -/
theorem IsBesselianPairWith.comp_right (h : IsBesselianPairWith 𝕜 a bDual A) (hA : 0 ≤ A)
    (T : E →L[𝕜] E) :
    IsBesselianPairWith 𝕜 a (fun n ↦ (bDual n).comp T) (A * ‖T‖) := fun x yDual ↦ by
  refine ⟨h.summable (T x) yDual, ?_⟩
  calc ∑' n, ‖bDual n (T x)‖ * ‖yDual (a n)‖
      ≤ A * ‖T x‖ * ‖yDual‖ := h.tsum_le (T x) yDual
    _ ≤ A * (‖T‖ * ‖x‖) * ‖yDual‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (T.le_opNorm x) hA) (norm_nonneg yDual)
    _ = A * ‖T‖ * ‖x‖ * ‖yDual‖ := by ring

/-- Transporting a quantitative Besselian pair along a continuous linear equivalence
`T : E ≃L[𝕜] F`. -/
theorem IsBesselianPairWith.map_equiv {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : IsBesselianPairWith 𝕜 a bDual A) (hA : 0 ≤ A) (T : E ≃L[𝕜] F) :
    IsBesselianPairWith 𝕜 (fun n ↦ T (a n)) (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap)
      (A * ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖) := fun y zDual ↦ by
  refine ⟨h.summable (T.symm y) (zDual.comp T.toContinuousLinearMap), ?_⟩
  calc ∑' n, ‖bDual n (T.symm y)‖ * ‖zDual (T (a n))‖
      ≤ A * ‖T.symm y‖ * ‖zDual.comp T.toContinuousLinearMap‖ :=
        h.tsum_le (T.symm y) (zDual.comp T.toContinuousLinearMap)
    _ ≤ A * (‖T.symm.toContinuousLinearMap‖ * ‖y‖) *
          (‖zDual‖ * ‖T.toContinuousLinearMap‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (T.symm.toContinuousLinearMap.le_opNorm y) hA)
          (ContinuousLinearMap.opNorm_comp_le zDual T.toContinuousLinearMap)
          (norm_nonneg _)
          (mul_nonneg hA (mul_nonneg (norm_nonneg _) (norm_nonneg y)))
    _ = A * ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ * ‖y‖ * ‖zDual‖ := by ring

/-- Nuclear/absolute-norm criterion: if `∑' n, ‖bDual n‖ * ‖a n‖ < ∞`, then `(a, bDual)` is a
Besselian pair with constant `∑' n, ‖bDual n‖ * ‖a n‖`. -/
theorem IsBesselianPairWith.of_summable_norm_mul
    (hs : Summable (fun n ↦ ‖bDual n‖ * ‖a n‖)) :
    IsBesselianPairWith 𝕜 a bDual (∑' n, ‖bDual n‖ * ‖a n‖) := fun x yDual ↦ by
  have hdom : Summable (fun n ↦ (‖bDual n‖ * ‖a n‖) * (‖x‖ * ‖yDual‖)) :=
    hs.mul_right (‖x‖ * ‖yDual‖)
  have hpt (n : ℕ) : ‖bDual n x‖ * ‖yDual (a n)‖ ≤ (‖bDual n‖ * ‖a n‖) * (‖x‖ * ‖yDual‖) :=
    calc ‖bDual n x‖ * ‖yDual (a n)‖
        ≤ (‖bDual n‖ * ‖x‖) * (‖yDual‖ * ‖a n‖) :=
          mul_le_mul ((bDual n).le_opNorm x) (yDual.le_opNorm (a n))
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖bDual n‖ * ‖a n‖) * (‖x‖ * ‖yDual‖) := by ring
  have hsum : Summable (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖) :=
    hdom.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hpt
  refine ⟨hsum, ?_⟩
  calc ∑' n, ‖bDual n x‖ * ‖yDual (a n)‖
      ≤ ∑' n, (‖bDual n‖ * ‖a n‖) * (‖x‖ * ‖yDual‖) := hsum.tsum_le_tsum hpt hdom
    _ = (∑' n, ‖bDual n‖ * ‖a n‖) * ‖x‖ * ‖yDual‖ := by rw [tsum_mul_right, mul_assoc]

/-- Splicing zeros into the primal sequence and arbitrary functionals `dDual` into the dual
sequence on a coinfinite set `I ⊆ ℕ` preserves `IsBesselianPairWith` with the exact same constant
`A`. -/
theorem IsBesselianPairWith.splice_zero_left {I : Set ℕ} (hIc : Iᶜ.Infinite)
    (h : IsBesselianPairWith 𝕜 a bDual A) (dDual : ℕ → StrongDual 𝕜 E) :
    IsBesselianPairWith 𝕜 (spliceSeq I (fun _ ↦ (0 : E)) a) (spliceSeq I dDual bDual) A := by
  classical
  intro x yDual
  have hIc' : (Set.ofPred (· ∉ I)).Infinite := by simpa [Set.ofPred, Set.compl_def] using hIc
  set f : ℕ → ℝ := fun k ↦
    ‖spliceSeq I dDual bDual k x‖ * ‖yDual (spliceSeq I (fun _ ↦ (0 : E)) a k)‖
  have hzero : ∀ k ∉ Set.range (Nat.nth (· ∉ I)), f k = 0 := fun k hk ↦ by
    rw [Nat.range_nth_of_infinite hIc'] at hk
    have hkI : k ∈ I := not_not.mp (by simpa [Set.mem_ofPred_eq] using hk)
    simp [f, spliceSeq_of_mem, hkI]
  have hcomp : f ∘ Nat.nth (· ∉ I) = fun j ↦ ‖bDual j x‖ * ‖yDual (a j)‖ := by
    ext j; simp [f, spliceSeq_nth_compl hIc]
  have hhas : HasSum f (∑' j, ‖bDual j x‖ * ‖yDual (a j)‖) := by
    rw [← (Nat.nth_strictMono hIc').injective.hasSum_iff hzero, hcomp]
    exact (h.summable x yDual).hasSum
  exact ⟨hhas.summable, hhas.tsum_eq.le.trans (h.tsum_le x yDual)⟩

end BesselianPairWith

section BesselianPairWithRCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over `ℝ` or `ℂ` on a nontrivial normed space, every Besselian constant is nonnegative. -/
theorem IsBesselianPairWith.nonneg [Nontrivial E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    {A : ℝ} (h : IsBesselianPairWith 𝕜 a bDual A) : 0 ≤ A := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨g, _, hg_apply⟩ := exists_dual_vector'' 𝕜 x
  have hgx : g ≠ 0 := by
    intro h0
    have hnorm : (‖x‖ : 𝕜) = 0 := by simpa [h0] using hg_apply.symm
    exact hx (norm_eq_zero.mp (by exact_mod_cast hnorm))
  exact h.nonneg_of_norm_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hgx)

end BesselianPairWithRCLike

/-! ### Besselian pairs and Besselian Schauder frames -/

section BesselianPair

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A pair `(a, bDual)` in `E × StrongDual 𝕜 E` is a *Besselian pair* if there exists a constant
`A > 0` such that `IsBesselianPairWith 𝕜 a bDual A`. -/
def IsBesselianPair (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ A : ℝ, 0 < A ∧ IsBesselianPairWith 𝕜 a bDual A

/-- A pair `(a, bDual)` is a *Besselian Schauder frame* of `E` if it is both a Schauder frame and
a Besselian pair of `E`. -/
def IsBesselianSchauderFrame (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  IsSchauderFrame 𝕜 a bDual ∧ IsBesselianPair 𝕜 a bDual

variable {𝕜} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

lemma isBesselianPair_def :
    IsBesselianPair 𝕜 a bDual ↔ ∃ A : ℝ, 0 < A ∧ IsBesselianPairWith 𝕜 a bDual A := Iff.rfl

@[simp, grind =]
lemma isBesselianPair_iff :
    IsBesselianPair 𝕜 a bDual ↔ ∃ A : ℝ, 0 < A ∧ IsBesselianPairWith 𝕜 a bDual A := Iff.rfl

/-- Having any real Besselian constant `A` is equivalent to having a positive constant `max A 1`. -/
theorem isBesselianPair_iff_exists :
    IsBesselianPair 𝕜 a bDual ↔ ∃ A : ℝ, IsBesselianPairWith 𝕜 a bDual A :=
  ⟨fun ⟨A, _, hA⟩ ↦ ⟨A, hA⟩, fun ⟨A, hA⟩ ↦
    ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right A 1), hA.mono (le_max_left A 1)⟩⟩

/-- Existence of a positive Besselian constant is equivalent to existence of a nonnegative one. -/
theorem isBesselianPair_iff_exists_nonneg :
    IsBesselianPair 𝕜 a bDual ↔ ∃ A : ℝ, 0 ≤ A ∧ IsBesselianPairWith 𝕜 a bDual A :=
  ⟨fun ⟨A, hpos, hA⟩ ↦ ⟨A, hpos.le, hA⟩, fun ⟨A, _, hA⟩ ↦ isBesselianPair_iff_exists.mpr ⟨A, hA⟩⟩

lemma IsBesselianPairWith.isBesselianPair {A : ℝ} (h : IsBesselianPairWith 𝕜 a bDual A) :
    IsBesselianPair 𝕜 a bDual :=
  isBesselianPair_iff_exists.mpr ⟨A, h⟩

lemma IsBesselianPair.summable (h : IsBesselianPair 𝕜 a bDual)
    (x : E) (yDual : StrongDual 𝕜 E) :
    Summable (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖) :=
  let ⟨_, _, hA⟩ := h; hA.summable x yDual

lemma IsBesselianPair.summable_apply_smul (h : IsBesselianPair 𝕜 a bDual)
    (x : E) (yDual : StrongDual 𝕜 E) :
    Summable (fun n ↦ ‖yDual (bDual n x • a n)‖) :=
  let ⟨_, _, hA⟩ := h; hA.summable_apply_smul x yDual

/-- Any pair with `Summable (fun n ↦ ‖bDual n‖ * ‖a n‖)` is a Besselian pair. -/
theorem IsBesselianPair.of_summable_norm_mul (hs : Summable (fun n ↦ ‖bDual n‖ * ‖a n‖)) :
    IsBesselianPair 𝕜 a bDual :=
  (IsBesselianPairWith.of_summable_norm_mul hs).isBesselianPair

/-- Post-composing the primal sequence of a Besselian pair by `T : E →L[𝕜] E` preserves
`IsBesselianPair`. -/
theorem IsBesselianPair.map_left (h : IsBesselianPair 𝕜 a bDual) (T : E →L[𝕜] E) :
    IsBesselianPair 𝕜 (fun n ↦ T (a n)) bDual := by
  obtain ⟨A, hpos, hA⟩ := h
  exact (hA.map_left hpos.le T).isBesselianPair

/-- Pre-composing the dual sequence of a Besselian pair by `T : E →L[𝕜] E` preserves
`IsBesselianPair`. -/
theorem IsBesselianPair.comp_right (h : IsBesselianPair 𝕜 a bDual) (T : E →L[𝕜] E) :
    IsBesselianPair 𝕜 a (fun n ↦ (bDual n).comp T) := by
  obtain ⟨A, hpos, hA⟩ := h
  exact (hA.comp_right hpos.le T).isBesselianPair

/-- Transporting a Besselian pair along a continuous linear equivalence `T : E ≃L[𝕜] F`. -/
theorem IsBesselianPair.map_equiv {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : IsBesselianPair 𝕜 a bDual) (T : E ≃L[𝕜] F) :
    IsBesselianPair 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  obtain ⟨A, hpos, hA⟩ := h
  exact (hA.map_equiv hpos.le T).isBesselianPair

/-- Splicing zeros into the primal sequence and arbitrary functionals on a coinfinite set `I`
preserves `IsBesselianPair`. -/
theorem IsBesselianPair.splice_zero_left {I : Set ℕ} (hIc : Iᶜ.Infinite)
    (h : IsBesselianPair 𝕜 a bDual) (dDual : ℕ → StrongDual 𝕜 E) :
    IsBesselianPair 𝕜 (spliceSeq I (fun _ ↦ (0 : E)) a) (spliceSeq I dDual bDual) := by
  obtain ⟨A, hpos, hA⟩ := h
  exact ⟨A, hpos, hA.splice_zero_left hIc dDual⟩

/-- Perturbation stability for `IsBesselianPair`. -/
theorem IsBesselianPair.add_perturbation (h : IsBesselianPair 𝕜 a bDual)
    {xSeq : ℕ → E} {yDualSeq : ℕ → StrongDual 𝕜 E} {α : ℝ}
    (hdiff : ∀ (x : E) (yDual : StrongDual 𝕜 E),
      Summable (fun n ↦ ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) ∧
        (∑' n, ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) ≤ α * ‖x‖ * ‖yDual‖) :
    IsBesselianPair 𝕜 xSeq yDualSeq := by
  obtain ⟨A, _, hA⟩ := h
  exact (hA.add_perturbation hdiff).isBesselianPair

/-- Split-form perturbation stability for `IsBesselianPair`. -/
theorem IsBesselianPair.add_perturbation_split (h : IsBesselianPair 𝕜 a bDual)
    {xSeq : ℕ → E} {yDualSeq : ℕ → StrongDual 𝕜 E} {α : ℝ}
    (hdiff : ∀ (x : E) (yDual : StrongDual 𝕜 E),
      Summable (fun n ↦
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ∧
        (∑' n,
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ≤
          α * ‖x‖ * ‖yDual‖) :
    IsBesselianPair 𝕜 xSeq yDualSeq := by
  obtain ⟨A, _, hA⟩ := h
  exact (hA.add_perturbation_split hdiff).isBesselianPair

lemma isBesselianSchauderFrame_def :
    IsBesselianSchauderFrame 𝕜 a bDual ↔
      IsSchauderFrame 𝕜 a bDual ∧ IsBesselianPair 𝕜 a bDual := Iff.rfl

@[simp, grind =]
lemma isBesselianSchauderFrame_iff :
    IsBesselianSchauderFrame 𝕜 a bDual ↔
      IsSchauderFrame 𝕜 a bDual ∧ IsBesselianPair 𝕜 a bDual := Iff.rfl

lemma IsBesselianSchauderFrame.isSchauderFrame (hf : IsBesselianSchauderFrame 𝕜 a bDual) :
    IsSchauderFrame 𝕜 a bDual := hf.1

lemma IsBesselianSchauderFrame.isBesselianPair (hf : IsBesselianSchauderFrame 𝕜 a bDual) :
    IsBesselianPair 𝕜 a bDual := hf.2

/-- Transporting a Besselian Schauder frame along a continuous linear equivalence
`T : E ≃L[𝕜] F`. -/
theorem IsBesselianSchauderFrame.map_equiv {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hf : IsBesselianSchauderFrame 𝕜 a bDual) (T : E ≃L[𝕜] F) :
    IsBesselianSchauderFrame 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) :=
  ⟨hf.isSchauderFrame.map_equiv T, hf.isBesselianPair.map_equiv T⟩

/-- Splicing zeros into the primal sequence and arbitrary functionals on a coinfinite set `I`
preserves `IsBesselianSchauderFrame`. -/
theorem IsBesselianSchauderFrame.splice_zero_left {I : Set ℕ} (hIc : Iᶜ.Infinite)
    (hf : IsBesselianSchauderFrame 𝕜 a bDual) (dDual : ℕ → StrongDual 𝕜 E) :
    IsBesselianSchauderFrame 𝕜 (spliceSeq I (fun _ ↦ (0 : E)) a) (spliceSeq I dDual bDual) :=
  ⟨hf.isSchauderFrame.splice_zero_left hIc dDual, hf.isBesselianPair.splice_zero_left hIc dDual⟩

/-- If `(xSeq, yDual)` is a Besselian pair and `∑ k < n, yDual k x • xSeq k → T x` for a
continuous linear equivalence `T : E ≃L[𝕜] E`, then both `(T⁻¹ ∘ xSeq, yDual)` and
`(xSeq, yDual ∘ T⁻¹)` are Besselian Schauder frames of `E`. -/
theorem isBesselianSchauderFrame_map_symm_of_tendsto (T : E ≃L[𝕜] E) {xSeq : ℕ → E}
    {yDual : ℕ → StrongDual 𝕜 E} (hB : IsBesselianPair 𝕜 xSeq yDual)
    (hT : ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, yDual k x • xSeq k) atTop (𝓝 (T x))) :
    IsBesselianSchauderFrame 𝕜 (fun n ↦ T.symm (xSeq n)) yDual ∧
      IsBesselianSchauderFrame 𝕜 xSeq (fun n ↦ (yDual n).comp T.symm.toContinuousLinearMap) := by
  have ⟨hf1, hf2⟩ := isSchauderFrame_map_symm_of_tendsto T hT
  exact ⟨⟨hf1, hB.map_left T.symm.toContinuousLinearMap⟩,
    ⟨hf2, hB.comp_right T.symm.toContinuousLinearMap⟩⟩

end BesselianPair

/-! ### Bridge to `WeakSeries.OrliczPettis` (Orlicz's theorem without completeness) -/

section OrliczBridge

variable {𝕜 E : Type*}

/-- Every Besselian pair with constant `A` produces weakly unconditionally Cauchy synthesis
series `n ↦ bDual n x • a n` for every `x : E`. -/
theorem IsBesselianPairWith.isWeaklyUnconditionallyCauchy_smul [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} {A : ℝ}
    (h : IsBesselianPairWith 𝕜 a bDual A) (x : E) :
    IsWeaklyUnconditionallyCauchy 𝕜 (fun n ↦ bDual n x • a n) := by
  rw [isWeaklyUnconditionallyCauchy_iff]
  exact fun yDual ↦ h.summable_apply_smul x yDual

/-- Every Besselian pair produces weakly unconditionally Cauchy synthesis series
`n ↦ bDual n x • a n` for every `x : E`. -/
theorem IsBesselianPair.isWeaklyUnconditionallyCauchy_smul [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (h : IsBesselianPair 𝕜 a bDual) (x : E) :
    IsWeaklyUnconditionallyCauchy 𝕜 (fun n ↦ bDual n x • a n) := by
  obtain ⟨_, _, hA⟩ := h
  exact hA.isWeaklyUnconditionallyCauchy_smul x

section RCLikeSeminormed

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- Over `ℝ` or `ℂ`, in any weakly sequentially complete seminormed space (with no completeness
or separability hypothesis on `E`), the synthesis series `n ↦ bDual n x • a n` of a quantitative
Besselian pair is unconditionally summable in norm. -/
theorem IsBesselianPairWith.summable_smul_of_isWeaklySeqComplete {A : ℝ}
    (h : IsBesselianPairWith 𝕜 a bDual A) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    Summable (fun n ↦ bDual n x • a n) :=
  (h.isWeaklyUnconditionallyCauchy_smul x).summable_of_isWeaklySeqComplete hwsc

/-- `HasSum` existence form of `IsBesselianPairWith.summable_smul_of_isWeaklySeqComplete`. -/
theorem IsBesselianPairWith.hasSum_smul_of_isWeaklySeqComplete {A : ℝ}
    (h : IsBesselianPairWith 𝕜 a bDual A) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    ∃ s : E, HasSum (fun n ↦ bDual n x • a n) s :=
  (h.isWeaklyUnconditionallyCauchy_smul x).hasSum_of_isWeaklySeqComplete hwsc

/-- **Unconditional summability of Besselian pairs**: in any weakly sequentially complete real or
complex seminormed space (no completeness or separability assumption on `E` needed), every
Besselian pair yields an unconditionally summable series `∑ bDual n x • a n` for every `x : E`. -/
theorem IsBesselianPair.summable_smul_of_isWeaklySeqComplete
    (h : IsBesselianPair 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    Summable (fun n ↦ bDual n x • a n) :=
  (h.isWeaklyUnconditionallyCauchy_smul x).summable_of_isWeaklySeqComplete hwsc

/-- `HasSum` existence form of `IsBesselianPair.summable_smul_of_isWeaklySeqComplete`. -/
theorem IsBesselianPair.hasSum_smul_of_isWeaklySeqComplete
    (h : IsBesselianPair 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    ∃ s : E, HasSum (fun n ↦ bDual n x • a n) s :=
  (h.isWeaklyUnconditionallyCauchy_smul x).hasSum_of_isWeaklySeqComplete hwsc

end RCLikeSeminormed

section RCLikeNormed

variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- In a weakly sequentially complete normed space over `ℝ` or `ℂ`, the synthesis series of a
Besselian Schauder frame has unconditional sum `x` for every `x : E`. -/
theorem IsBesselianSchauderFrame.hasSum_of_isWeaklySeqComplete
    (hf : IsBesselianSchauderFrame 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    HasSum (fun n ↦ bDual n x • a n) x := by
  obtain ⟨s, hs⟩ := hf.isBesselianPair.hasSum_smul_of_isWeaklySeqComplete hwsc x
  have hsx : s = x := tendsto_nhds_unique hs.tendsto_sum_nat (isSchauderFrame_iff.mp hf.1 x)
  rwa [hsx] at hs

/-- Every Besselian Schauder frame in a weakly sequentially complete real or complex normed space is
an unconditional Schauder frame (with no completeness or separability assumption on `E`). -/
theorem IsBesselianSchauderFrame.isUnconditionalSchauderFrame_of_isWeaklySeqComplete
    (hf : IsBesselianSchauderFrame 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) :
    IsUnconditionalSchauderFrame 𝕜 a bDual := by
  rw [isUnconditionalSchauderFrame_iff]
  exact fun x ↦ hf.hasSum_of_isWeaklySeqComplete hwsc x

end RCLikeNormed

end OrliczBridge

/-! ### Hahn--Banach norm bounds and bounded synthesis operator -/

section SynthesisOperator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Weak-absolute Hahn--Banach sum bound**: if `u : ℕ → E` has unconditional sum `s` and
`∑' n, ‖yDual (u n)‖ ≤ C * ‖yDual‖` for every `yDual : StrongDual 𝕜 E` with `0 ≤ C`, then
`‖s‖ ≤ C`. -/
theorem norm_le_of_hasSum_weak_bound {u : ℕ → E} {s : E} {C : ℝ} (hC : 0 ≤ C)
    (hs : HasSum u s)
    (hbound : ∀ yDual : StrongDual 𝕜 E,
      Summable (fun n ↦ ‖yDual (u n)‖) ∧ (∑' n, ‖yDual (u n)‖) ≤ C * ‖yDual‖) :
    ‖s‖ ≤ C := by
  obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector'' 𝕜 s
  have hg_sum : HasSum (fun n ↦ g (u n)) (g s) := hs.map g g.continuous
  calc ‖s‖ = ‖((‖s‖ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg s)]
    _ = ‖g s‖ := by rw [← hg_apply]
    _ = ‖∑' n, g (u n)‖ := by rw [hg_sum.tsum_eq]
    _ ≤ ∑' n, ‖g (u n)‖ := norm_tsum_le_tsum_norm (hbound g).1
    _ ≤ C * ‖g‖ := (hbound g).2
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hg_norm hC
    _ = C := mul_one C

/-- Norm bound for any unconditional sum of a quantitative Besselian pair. -/
theorem IsBesselianPairWith.norm_of_hasSum_le {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} {A : ℝ}
    (hA : 0 ≤ A) (h : IsBesselianPairWith 𝕜 a bDual A) {x s : E}
    (hs : HasSum (fun n ↦ bDual n x • a n) s) :
    ‖s‖ ≤ A * ‖x‖ :=
  norm_le_of_hasSum_weak_bound (mul_nonneg hA (norm_nonneg x)) hs fun yDual ↦
    ⟨h.summable_apply_smul x yDual, h.tsum_norm_apply_smul_le x yDual⟩

/-- Norm bound on `∑' n, bDual n x • a n` for a quantitative Besselian pair in a weakly
sequentially complete real or complex normed space. -/
theorem IsBesselianPairWith.norm_tsum_le {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} {A : ℝ}
    (hA : 0 ≤ A) (h : IsBesselianPairWith 𝕜 a bDual A) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    ‖∑' n, bDual n x • a n‖ ≤ A * ‖x‖ :=
  h.norm_of_hasSum_le hA (h.summable_smul_of_isWeaklySeqComplete hwsc x).hasSum

/-- Difference-sum norm bound under a weak-absolute bound on
`yDual (yDualSeq n x • xSeq n - bDual n x • a n)`. -/
theorem norm_sub_le_of_hasSum_weak_bound {a xSeq : ℕ → E} {bDual yDualSeq : ℕ → StrongDual 𝕜 E}
    {α : ℝ} (hα : 0 ≤ α) {x s₁ s₂ : E}
    (hs₁ : HasSum (fun n ↦ yDualSeq n x • xSeq n) s₁)
    (hs₂ : HasSum (fun n ↦ bDual n x • a n) s₂)
    (hbound : ∀ yDual : StrongDual 𝕜 E,
      Summable (fun n ↦ ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) ∧
        (∑' n, ‖yDual (yDualSeq n x • xSeq n - bDual n x • a n)‖) ≤ α * ‖x‖ * ‖yDual‖) :
    ‖s₁ - s₂‖ ≤ α * ‖x‖ :=
  norm_le_of_hasSum_weak_bound (mul_nonneg hα (norm_nonneg x)) (hs₁.sub hs₂) hbound

/-- Split-form difference-sum norm bound under a weak-absolute bound on
`yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)`. -/
theorem norm_sub_le_of_hasSum_weak_split_bound {a xSeq : ℕ → E}
    {bDual yDualSeq : ℕ → StrongDual 𝕜 E} {α : ℝ} (hα : 0 ≤ α) {x s₁ s₂ : E}
    (hs₁ : HasSum (fun n ↦ yDualSeq n x • xSeq n) s₁)
    (hs₂ : HasSum (fun n ↦ bDual n x • a n) s₂)
    (hbound : ∀ yDual : StrongDual 𝕜 E,
      Summable (fun n ↦
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ∧
        (∑' n,
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ≤
          α * ‖x‖ * ‖yDual‖) :
    ‖s₁ - s₂‖ ≤ α * ‖x‖ :=
  norm_sub_le_of_hasSum_weak_bound hα hs₁ hs₂ fun yDual ↦ by
    simpa only [apply_smul_sub_apply_smul] using hbound yDual

/-- Difference `tsum` norm bound for two unconditionally summable synthesis series. -/
theorem norm_tsum_sub_tsum_le {a xSeq : ℕ → E} {bDual yDualSeq : ℕ → StrongDual 𝕜 E}
    {α : ℝ} (hα : 0 ≤ α) (x : E)
    (hs₁ : Summable (fun n ↦ yDualSeq n x • xSeq n))
    (hs₂ : Summable (fun n ↦ bDual n x • a n))
    (hbound : ∀ yDual : StrongDual 𝕜 E,
      Summable (fun n ↦
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ∧
        (∑' n,
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ≤
          α * ‖x‖ * ‖yDual‖) :
    ‖(∑' n, yDualSeq n x • xSeq n) - (∑' n, bDual n x • a n)‖ ≤ α * ‖x‖ :=
  norm_sub_le_of_hasSum_weak_split_bound hα hs₁.hasSum hs₂.hasSum hbound

/-- The bounded linear synthesis operator `x ↦ ∑' n, bDual n x • a n` associated to a Besselian
pair `(a, bDual)` on a weakly sequentially complete real or complex normed space. -/
noncomputable def besselianSynthesisCLM {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hB : IsBesselianPair 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) : E →L[𝕜] E :=
  let A : ℝ := Classical.choose hB
  have hspec : 0 < A ∧ IsBesselianPairWith 𝕜 a bDual A := Classical.choose_spec hB
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n, bDual n x • a n
      map_add' := fun x y ↦ by
        have hx := hB.summable_smul_of_isWeaklySeqComplete hwsc x
        have hy := hB.summable_smul_of_isWeaklySeqComplete hwsc y
        simpa only [map_add, add_smul] using hx.tsum_add hy
      map_smul' := fun c x ↦ by
        have hx := hB.summable_smul_of_isWeaklySeqComplete hwsc x
        simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul]
        exact (hx.hasSum.const_smul c).tsum_eq }
    A
    (fun x ↦ hspec.2.norm_tsum_le hspec.1.le hwsc x)

lemma besselianSynthesisCLM_def {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hB : IsBesselianPair 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    besselianSynthesisCLM hB hwsc x = ∑' n, bDual n x • a n := by rfl

@[simp, grind =]
lemma besselianSynthesisCLM_apply {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hB : IsBesselianPair 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    besselianSynthesisCLM hB hwsc x = ∑' n, bDual n x • a n := by rfl

/-- The synthesis series `n ↦ bDual n x • a n` has unconditional sum
`besselianSynthesisCLM hB hwsc x`. -/
theorem hasSum_besselianSynthesisCLM {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hB : IsBesselianPair 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) (x : E) :
    HasSum (fun n ↦ bDual n x • a n) (besselianSynthesisCLM hB hwsc x) :=
  (hB.summable_smul_of_isWeaklySeqComplete hwsc x).hasSum

/-- The operator norm of `besselianSynthesisCLM` is bounded by any nonnegative Besselian constant
`A` of `(a, bDual)`. -/
theorem norm_besselianSynthesisCLM_le {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hB : IsBesselianPair 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) {A : ℝ}
    (hA : 0 ≤ A) (hAw : IsBesselianPairWith 𝕜 a bDual A) :
    ‖besselianSynthesisCLM hB hwsc‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound _ hA fun x ↦ hAw.norm_tsum_le hA hwsc x

/-- For a Besselian Schauder frame in a weakly sequentially complete normed space, the synthesis
operator is the identity operator. -/
theorem besselianSynthesisCLM_eq_id {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hf : IsBesselianSchauderFrame 𝕜 a bDual) (hwsc : IsWeaklySeqComplete 𝕜 E) :
    besselianSynthesisCLM hf.isBesselianPair hwsc = ContinuousLinearMap.id 𝕜 E := by
  ext x
  exact (hf.hasSum_of_isWeaklySeqComplete hwsc x).tsum_eq

/-- Operator-norm bound for the difference of two Besselian synthesis operators under a
weak-absolute split perturbation bound `α`. -/
theorem norm_besselianSynthesisCLM_sub_le {a xSeq : ℕ → E}
    {bDual yDualSeq : ℕ → StrongDual 𝕜 E}
    (hxy : IsBesselianPair 𝕜 xSeq yDualSeq) (hab : IsBesselianPair 𝕜 a bDual)
    (hwsc : IsWeaklySeqComplete 𝕜 E) {α : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ (x : E) (yDual : StrongDual 𝕜 E),
      Summable (fun n ↦
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ∧
        (∑' n,
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ≤
          α * ‖x‖ * ‖yDual‖) :
    ‖besselianSynthesisCLM hxy hwsc - besselianSynthesisCLM hab hwsc‖ ≤ α :=
  ContinuousLinearMap.opNorm_le_bound _ hα fun x ↦ by
    simpa only [sub_apply, besselianSynthesisCLM_apply] using
      norm_tsum_sub_tsum_le hα x
        (hxy.summable_smul_of_isWeaklySeqComplete hwsc x)
        (hab.summable_smul_of_isWeaklySeqComplete hwsc x)
        (hbound x)

/-- Operator-norm distance from `besselianSynthesisCLM hxy hwsc` to `id` when `(a, bDual)` is a
Besselian Schauder frame. -/
theorem norm_besselianSynthesisCLM_sub_id_le {a xSeq : ℕ → E}
    {bDual yDualSeq : ℕ → StrongDual 𝕜 E}
    (hxy : IsBesselianPair 𝕜 xSeq yDualSeq) (hf : IsBesselianSchauderFrame 𝕜 a bDual)
    (hwsc : IsWeaklySeqComplete 𝕜 E) {α : ℝ} (hα : 0 ≤ α)
    (hbound : ∀ (x : E) (yDual : StrongDual 𝕜 E),
      Summable (fun n ↦
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ∧
        (∑' n,
          ‖yDualSeq n x * yDual (xSeq n - a n) + (yDualSeq n - bDual n) x * yDual (a n)‖) ≤
          α * ‖x‖ * ‖yDual‖) :
    ‖besselianSynthesisCLM hxy hwsc - ContinuousLinearMap.id 𝕜 E‖ ≤ α := by
  rw [← besselianSynthesisCLM_eq_id hf hwsc]
  exact norm_besselianSynthesisCLM_sub_le hxy hf.isBesselianPair hwsc hα hbound

end SynthesisOperator

/-! ### Positive and negative nontrivial witnesses -/

section Witnesses

private lemma le_of_sq_le_sq_nonneg {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) :
    u ≤ v := by
  nlinarith

/-- Positive witness: the canonical orthonormal pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is a quantitative
Besselian pair with sharp constant `1`. -/
theorem isBesselianPairWith_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsBesselianPairWith 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) 1 := by
  intro x yDual
  have hbound : ∀ s : Finset ℕ,
      ∑ n ∈ s, ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n x‖ *
        ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖ ≤ 1 * ‖x‖ * ‖yDual‖ := fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ ‖x n‖)
      (fun n ↦ ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖)
    have hmem : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
      simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hx_sq : ∑ n ∈ s, ‖x n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have htsum : ‖x‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
      calc ∑ n ∈ s, ‖x n‖ ^ 2 = ∑ n ∈ s, ‖x n‖ ^ (2 : ℝ) := by simp
        _ ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := hmem.sum_le_tsum s fun _ _ ↦ by positivity
        _ = ‖x‖ ^ (2 : ℝ) := htsum.symm
        _ = ‖x‖ ^ 2 := Real.rpow_two _
    have hy_sq : ∑ n ∈ s, ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖ ^ 2 ≤ ‖yDual‖ ^ 2 := by
      have : (2 : ℝ≥0∞).HolderConjugate 2 :=
        ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
      have hraw := ContinuousLinearMap.sum_norm_lp_single_rpow_le (p := 2) (by simp) yDual s
      simpa [Real.rpow_two] using hraw
    have hsq : (∑ n ∈ s, ‖x n‖ * ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖) ^ 2 ≤
        (‖x‖ * ‖yDual‖) ^ 2 :=
      calc (∑ n ∈ s, ‖x n‖ * ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖) ^ 2
          ≤ (∑ n ∈ s, ‖x n‖ ^ 2) * (∑ n ∈ s, ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖ ^ 2) := hcs
        _ ≤ ‖x‖ ^ 2 * ‖yDual‖ ^ 2 :=
            mul_le_mul hx_sq hy_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (‖x‖ * ‖yDual‖) ^ 2 := by ring
    simpa only [lp.evalCLM_apply, one_mul] using le_of_sq_le_sq_nonneg
      (mul_nonneg (norm_nonneg x) (norm_nonneg yDual)) hsq
  have hsum : Summable (fun n : ℕ ↦ ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n x‖ *
      ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖) :=
    summable_of_sum_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

/-- Positive witness: the canonical orthonormal pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is a Besselian
pair. -/
theorem isBesselianPair_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsBesselianPair 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) :=
  ⟨1, zero_lt_one, isBesselianPairWith_lp_two 𝕜⟩

/-- Positive witness: the canonical coordinate frame on `lp (fun _ : ℕ ↦ 𝕜) 2` is a Besselian
Schauder frame. -/
theorem isBesselianSchauderFrame_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsBesselianSchauderFrame 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) :=
  ⟨isSchauderFrame_lp_two 𝕜, isBesselianPair_lp_two 𝕜⟩

/-- Positive finite-dimensional witness: the zero-padded orthonormal basis of
`EuclideanSpace 𝕜 (Fin 2)` is a quantitative Besselian pair with constant `1`. -/
theorem isBesselianPairWith_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsBesselianPairWith 𝕜
      (fun n : ℕ ↦ if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0)
      (fun n : ℕ ↦ if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ else
        (0 : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) 1 := by
  let a : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun n ↦
    if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0
  let bDual : ℕ → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := fun n ↦
    if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ else 0
  intro x yDual
  have hhas : HasSum (fun n ↦ ‖bDual n x‖ * ‖yDual (a n)‖)
      (∑ k ∈ Finset.range 2, ‖bDual k x‖ * ‖yDual (a k)‖) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hge : ¬ n < 2 := by simpa [Finset.mem_range] using hn
      simp only [a, bDual, dite_eq_right hge, map_zero, norm_zero, mul_zero]
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq, one_mul]
  let e0 : EuclideanSpace 𝕜 (Fin 2) := PiLp.single (2 : ℝ≥0∞) (0 : Fin 2) (1 : 𝕜)
  let e1 : EuclideanSpace 𝕜 (Fin 2) := PiLp.single (2 : ℝ≥0∞) (1 : Fin 2) (1 : 𝕜)
  have hsum_eq : ∑ k ∈ Finset.range 2, ‖bDual k x‖ * ‖yDual (a k)‖ =
      ‖x 0‖ * ‖yDual e0‖ + ‖x 1‖ * ‖yDual e1‖ := by
    simp [a, bDual, e0, e1, Finset.sum_range_succ]
  rw [hsum_eq]
  have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  set c0 : 𝕜 := yDual e0
  set c1 : 𝕜 := yDual e1
  set v : EuclideanSpace 𝕜 (Fin 2) := conj c0 • e0 + conj c1 • e1
  have hv_sq : ‖v‖ ^ 2 = ‖c0‖ ^ 2 + ‖c1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, e0, e1, Fin.sum_univ_two]
  have hy_v : yDual v = ((‖c0‖ ^ 2 + ‖c1‖ ^ 2 : ℝ) : 𝕜) := by
    have h0 : conj c0 * c0 = ((‖c0‖ ^ 2 : ℝ) : 𝕜) := by
      rw [mul_comm, RCLike.mul_conj]; norm_cast
    have h1 : conj c1 * c1 = ((‖c1‖ ^ 2 : ℝ) : 𝕜) := by
      rw [mul_comm, RCLike.mul_conj]; norm_cast
    simp only [v, map_add, map_smul, smul_eq_mul, c0, c1]
    rw [h0, h1]
  have hS_nonneg : 0 ≤ ‖c0‖ ^ 2 + ‖c1‖ ^ 2 := by positivity
  have hy_sq : ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤ ‖yDual‖ ^ 2 := by
    have hle : ‖yDual v‖ ≤ ‖yDual‖ * ‖v‖ := yDual.le_opNorm v
    rw [hy_v, RCLike.norm_ofReal, abs_of_nonneg hS_nonneg] at hle
    have hsq : (‖c0‖ ^ 2 + ‖c1‖ ^ 2) ^ 2 ≤ (‖yDual‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ hS_nonneg hle 2
    rw [mul_pow, hv_sq] at hsq
    rcases hS_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0]; exact sq_nonneg _
    · nlinarith
  have hcs : (‖x 0‖ * ‖c0‖ + ‖x 1‖ * ‖c1‖) ^ 2 ≤
      (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) * (‖c0‖ ^ 2 + ‖c1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x 0‖ * ‖c1‖ - ‖x 1‖ * ‖c0‖)]
  refine le_of_sq_le_sq_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg yDual)) ?_
  calc (‖x 0‖ * ‖c0‖ + ‖x 1‖ * ‖c1‖) ^ 2
      ≤ (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) * (‖c0‖ ^ 2 + ‖c1‖ ^ 2) := hcs
    _ = ‖x‖ ^ 2 * (‖c0‖ ^ 2 + ‖c1‖ ^ 2) := by rw [hx_sq]
    _ ≤ ‖x‖ ^ 2 * ‖yDual‖ ^ 2 := mul_le_mul_of_nonneg_left hy_sq (sq_nonneg _)
    _ = (‖x‖ * ‖yDual‖) ^ 2 := by ring

/-- Positive finite-dimensional witness: the zero-padded orthonormal basis of
`EuclideanSpace 𝕜 (Fin 2)` is a Besselian pair. -/
theorem isBesselianPair_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsBesselianPair 𝕜
      (fun n : ℕ ↦ if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0)
      (fun n : ℕ ↦ if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ else
        (0 : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) :=
  ⟨1, zero_lt_one, isBesselianPairWith_euclideanSpace_fin_two 𝕜⟩

/-- Positive finite-dimensional witness: the zero-padded orthonormal basis of
`EuclideanSpace 𝕜 (Fin 2)` is a Besselian Schauder frame. -/
theorem isBesselianSchauderFrame_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsBesselianSchauderFrame 𝕜
      (fun n : ℕ ↦ if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0)
      (fun n : ℕ ↦ if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ else
        (0 : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) :=
  ⟨isSchauderFrame_euclideanSpace_fin_two 𝕜, isBesselianPair_euclideanSpace_fin_two 𝕜⟩

/-- Negative witness: the constant-one pair `(1, id)` on `ℝ` is not a quantitative Besselian pair
for any constant `A : ℝ` (`∑ 1 = ∞`). -/
theorem not_isBesselianPairWith_const_one_real (A : ℝ) :
    ¬ IsBesselianPairWith ℝ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) A := by
  intro h
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa using h.summable (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- Negative witness: the constant-one pair `(1, id)` on `ℝ` is not a Besselian pair. -/
theorem not_isBesselianPair_const_one_real :
    ¬ IsBesselianPair ℝ (fun _ : ℕ ↦ (1 : ℝ)) (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) := by
  rintro ⟨A, _, hA⟩
  exact not_isBesselianPairWith_const_one_real A hA

/-- Positive Besselian witness: the zero pair `(0, 0)` is a Besselian pair on any seminormed space
(including nontrivial ones). -/
theorem isBesselianPair_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsBesselianPair 𝕜 (0 : ℕ → E) (0 : ℕ → StrongDual 𝕜 E) :=
  ⟨1, zero_lt_one, isBesselianPairWith_zero_left 0 zero_le_one⟩

/-- Negative witness: on any nontrivial normed space, the zero pair `(0, 0)` is a Besselian pair
yet fails to be a Besselian Schauder frame. -/
theorem not_isBesselianSchauderFrame_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ IsBesselianSchauderFrame 𝕜 (0 : ℕ → E) (0 : ℕ → StrongDual 𝕜 E) :=
  fun hf ↦ not_isSchauderFrame_zero 𝕜 hf.isSchauderFrame

/-- Separating witness on `lp (fun _ : ℕ ↦ 𝕜) 2`: the shifted coordinate pair is Besselian
(not merely zero!) yet fails to be a Besselian Schauder frame. -/
theorem isBesselianPair_lp_two_shift (𝕜 : Type*) [RCLike 𝕜] :
    IsBesselianPair 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n + 1) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n + 1)) := by
  refine ⟨1, zero_lt_one, fun x yDual ↦ ?_⟩
  have hbase := isBesselianPairWith_lp_two 𝕜 x yDual
  have hcomp : Summable (fun n : ℕ ↦
      ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n + 1) x‖ *
        ‖yDual (lp.single (2 : ℝ≥0∞) (n + 1) (1 : 𝕜))‖) :=
    hbase.1.comp_injective Nat.succ_injective
  refine ⟨hcomp, ?_⟩
  have hle : (∑' n : ℕ, ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n + 1) x‖ *
      ‖yDual (lp.single (2 : ℝ≥0∞) (n + 1) (1 : 𝕜))‖) ≤
      ∑' n : ℕ, ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n x‖ *
        ‖yDual (lp.single (2 : ℝ≥0∞) n (1 : 𝕜))‖ := by
    have hsplit := hbase.1.tsum_eq_zero_add
    have hnn : 0 ≤ ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 0 x‖ *
        ‖yDual (lp.single (2 : ℝ≥0∞) 0 (1 : 𝕜))‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  exact hle.trans hbase.2

/-- Negative witness: the shifted coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is not a Besselian
Schauder frame. -/
theorem not_isBesselianSchauderFrame_lp_two_shift (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsBesselianSchauderFrame 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n + 1) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n + 1)) :=
  fun hf ↦ not_isSchauderFrame_lp_two_shift 𝕜 hf.isSchauderFrame

end Witnesses

end NormedSpace
