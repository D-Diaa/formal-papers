module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Vector.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Deletion Channels, Retention-Mask Subsequence Kernels, and Operational Block Codes

Variable-length bounded binary output words `BoundedBitWord n`, retention-mask subsequence
extraction `maskSubseq`, Bernoulli retention-mask probability weights `maskProb`, the binary
deletion channel probability mass function `deletionWordPMF` and discrete channel kernel
`deletionChannel`, the one-step bit-prepending recursion, linear expected output length,
Rahmati–Duman two-stage deletion channel fragmentation and monadic composition, deterministic
deletion block codes `DeletionBlockCode`, uniform-message average decoding error `deletionAvgError`,
block code rate `deletionCodeRate`, achievable rates `IsAchievableDeletionRate`, and operational
deletion channel capacity `deletionCapacity`.

## Main declarations

- `PaperLib.InformationTheory.BoundedBitWord`, `PaperLib.InformationTheory.BoundedBitWord.nil`,
  `PaperLib.InformationTheory.BoundedBitWord.cons`,
  `PaperLib.InformationTheory.BoundedBitWord.castLE`,
  `PaperLib.InformationTheory.BoundedBitWord.ofVector`.
- `PaperLib.InformationTheory.maskSubseq`, `PaperLib.InformationTheory.length_maskSubseq_le`,
  `PaperLib.InformationTheory.length_maskSubseq_eq_count_true`.
- `PaperLib.InformationTheory.maskProb`, `PaperLib.InformationTheory.maskProb_nonneg`,
  `PaperLib.InformationTheory.maskProb_eq_pow_sub`,
  `PaperLib.InformationTheory.sum_maskProb_vector`.
- `PaperLib.InformationTheory.deletionMaskPMF`, `PaperLib.InformationTheory.deletionWordPMF`,
  `PaperLib.InformationTheory.toReal_deletionWordPMF_apply`,
  `PaperLib.InformationTheory.deletionChannel`.
- `PaperLib.InformationTheory.deletionWordPMF_nil`,
  `PaperLib.InformationTheory.deletionWordPMF_map_castLE`,
  `PaperLib.InformationTheory.toReal_deletionWordPMF_cons`,
  `PaperLib.InformationTheory.sum_toReal_deletionWordPMF_cons`,
  `PaperLib.InformationTheory.deletionWordPMF_expected_length`,
  `PaperLib.InformationTheory.deletionWordPMF_one`.
- `PaperLib.InformationTheory.deletionWordPMF_bind_composition`,
  `PaperLib.InformationTheory.toReal_deletionWordPMF_composition`,
  `PaperLib.InformationTheory.deletionWordPMF_thinning_expected_length`.
- `PaperLib.InformationTheory.DeletionBlockCode`, `PaperLib.InformationTheory.deletionWordError`,
  `PaperLib.InformationTheory.deletionAvgError`, `PaperLib.InformationTheory.deletionCodeRate`,
  `PaperLib.InformationTheory.IsAchievableDeletionRate`,
  `PaperLib.InformationTheory.isAchievableDeletionRate_zero`,
  `PaperLib.InformationTheory.deletionCapacity`.

## References

- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, Wiley, 2006,
  ISBN `978-0-471-24195-9`, Zbl `1140.94001`.
- Imre Csiszár and János Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, Cambridge University Press, 2011, ISBN `978-0-521-19681-9`, Zbl `1256.94002`.
- R. L. Dobrushin, "The Shannon's theorems for channels with synchronization errors",
  *Problems of Information Transmission*, 1967, Zbl `0272.94010`.
- Michael Mitzenmacher, "A survey of results for deletion channels and related synchronization
  channels", *Probability Surveys*, 2009, `doi:10.1214/08-ps141`.
- Dario Fertonani and Tolga M. Duman, "Novel Bounds on the Capacity of the Binary Deletion
  Channel", *IEEE Transactions on Information Theory*, 2010, `doi:10.1109/tit.2010.2046210`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### Bounded binary words and canonical embeddings -/

/-- The finite output alphabet $\mathcal{Y}_n = \bigsqcup_{k=0}^n \{0, 1\}^k$ of binary words of
length at most `n`. -/
abbrev BoundedBitWord (n : ℕ) : Type := {y : List Bool // y.length ≤ n}

namespace BoundedBitWord

/-- Equivalence between `BoundedBitWord n` and the sigma type
`(k : Fin (n + 1)) × List.Vector Bool k.val` stratified by exact word length. -/
def sigmaVectorEquiv (n : ℕ) : ((k : Fin (n + 1)) × List.Vector Bool k.val) ≃ BoundedBitWord n where
  toFun kv := ⟨kv.2.1, kv.2.2.le.trans (Nat.lt_succ_iff.mp kv.1.2)⟩
  invFun y := ⟨⟨y.1.length, Nat.lt_succ_of_le y.2⟩, ⟨y.1, rfl⟩⟩
  left_inv := fun ⟨⟨k, hk⟩, ⟨v, hv⟩⟩ ↦ by
    dsimp at hv ⊢
    subst hv
    rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance instDecidableEq (n : ℕ) : DecidableEq (BoundedBitWord n) :=
  inferInstanceAs (DecidableEq {y : List Bool // y.length ≤ n})

instance instFintype (n : ℕ) : Fintype (BoundedBitWord n) :=
  Fintype.ofEquiv ((k : Fin (n + 1)) × List.Vector Bool k.val) (sigmaVectorEquiv n)

/-- The empty word `[]` as an element of `BoundedBitWord n`. -/
def nil (n : ℕ) : BoundedBitWord n := ⟨[], Nat.zero_le n⟩

/-- Definitional unfolding of `BoundedBitWord.nil`. -/
lemma nil_def (n : ℕ) : nil n = ⟨[], Nat.zero_le n⟩ := by rfl

/-- Underlying list of `BoundedBitWord.nil n`. -/
@[simp, grind =]
theorem val_nil (n : ℕ) : (nil n).1 = [] := by rfl

instance instNonempty (n : ℕ) : Nonempty (BoundedBitWord n) := ⟨nil n⟩

/-- Prepending a bit `c : Bool` to a bounded binary word `y : BoundedBitWord n` produces a bounded
binary word in `BoundedBitWord (n + 1)`. -/
def cons {n : ℕ} (c : Bool) (y : BoundedBitWord n) : BoundedBitWord (n + 1) :=
  ⟨c :: y.1, Nat.succ_le_succ y.2⟩

/-- Definitional unfolding of `BoundedBitWord.cons`. -/
lemma cons_def {n : ℕ} (c : Bool) (y : BoundedBitWord n) :
    cons c y = ⟨c :: y.1, Nat.succ_le_succ y.2⟩ := by rfl

/-- Underlying list of `BoundedBitWord.cons c y`. -/
@[simp, grind =]
theorem val_cons {n : ℕ} (c : Bool) (y : BoundedBitWord n) : (cons c y).1 = c :: y.1 := by rfl

/-- Prepending a bit `c` is injective on `BoundedBitWord n`. -/
theorem cons_injective {n : ℕ} (c : Bool) : Function.Injective (cons (n := n) c) := by
  intro y₁ y₂ h
  ext1
  have hval : c :: y₁.1 = c :: y₂.1 := congrArg Subtype.val h
  exact (List.cons.inj hval).2

/-- Length-relaxation inclusion $\iota_{k,n} : \mathcal{Y}_k \hookrightarrow \mathcal{Y}_n$ for
`k ≤ n`. -/
def castLE {k n : ℕ} (h : k ≤ n) (y : BoundedBitWord k) : BoundedBitWord n :=
  ⟨y.1, y.2.trans h⟩

/-- Definitional unfolding of `BoundedBitWord.castLE`. -/
lemma castLE_def {k n : ℕ} (h : k ≤ n) (y : BoundedBitWord k) :
    castLE h y = ⟨y.1, y.2.trans h⟩ := by rfl

/-- Underlying list of `BoundedBitWord.castLE h y`. -/
@[simp, grind =]
theorem val_castLE {k n : ℕ} (h : k ≤ n) (y : BoundedBitWord k) : (castLE h y).1 = y.1 := by rfl

/-- The length-relaxation embedding `BoundedBitWord.castLE h` is injective. -/
theorem castLE_injective {k n : ℕ} (h : k ≤ n) : Function.Injective (castLE h) := by
  rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hEq
  exact Subtype.ext (congrArg (fun z : BoundedBitWord n ↦ z.1) hEq)

/-- Canonical inclusion of a fixed-length binary vector `List.Vector Bool n` into
`BoundedBitWord n`. -/
def ofVector {n : ℕ} (x : List.Vector Bool n) : BoundedBitWord n :=
  ⟨x.1, x.2.le⟩

/-- Definitional unfolding of `BoundedBitWord.ofVector`. -/
lemma ofVector_def {n : ℕ} (x : List.Vector Bool n) : ofVector x = ⟨x.1, x.2.le⟩ := by rfl

/-- Underlying list of `BoundedBitWord.ofVector x`. -/
@[simp, grind =]
theorem val_ofVector {n : ℕ} (x : List.Vector Bool n) : (ofVector x).1 = x.1 := by rfl

/-- `BoundedBitWord.ofVector` is injective. -/
theorem ofVector_injective (n : ℕ) : Function.Injective (ofVector (n := n)) := by
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
  exact Subtype.ext (congrArg (fun z : BoundedBitWord n ↦ z.1) hEq)

end BoundedBitWord

/-! ### Retention-mask subsequence extraction -/

/-- Subsequence $x_e$ of an input bit list `x : List Bool` retained by a Boolean mask
`e : List Bool`, keeping coordinates aligned with `true` and deleting coordinates aligned with
`false`. -/
def maskSubseq : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | b :: xs, true :: es => b :: maskSubseq xs es
  | _ :: xs, false :: es => maskSubseq xs es

/-- `maskSubseq` with an empty input word returns `[]`. -/
@[simp, grind =]
theorem maskSubseq_nil_left (e : List Bool) : maskSubseq [] e = [] := by
  cases e <;> rfl

/-- `maskSubseq` with an empty retention mask returns `[]`. -/
@[simp, grind =]
theorem maskSubseq_nil_right (x : List Bool) : maskSubseq x [] = [] := by
  cases x <;> rfl

/-- When the leading mask bit is `true`, `maskSubseq` retains the leading input bit `b`. -/
@[simp, grind =]
theorem maskSubseq_cons_true (b : Bool) (xs es : List Bool) :
    maskSubseq (b :: xs) (true :: es) = b :: maskSubseq xs es := by rfl

/-- When the leading mask bit is `false`, `maskSubseq` deletes the leading input bit `b`. -/
@[simp, grind =]
theorem maskSubseq_cons_false (b : Bool) (xs es : List Bool) :
    maskSubseq (b :: xs) (false :: es) = maskSubseq xs es := by rfl

/-- The length of `maskSubseq x e` never exceeds the length of the input word `x`. -/
theorem length_maskSubseq_le (x e : List Bool) : (maskSubseq x e).length ≤ x.length := by
  induction x generalizing e with
  | nil => simp
  | cons b xs ih =>
    cases e with
    | nil => simp
    | cons m es =>
      cases m with
      | false =>
        simp only [maskSubseq_cons_false, List.length_cons]
        exact (ih es).trans (Nat.le_succ _)
      | true =>
        simp only [maskSubseq_cons_true, List.length_cons]
        exact Nat.succ_le_succ (ih es)

/-- When the input word `x` and retention mask `e` have equal length, the length of `maskSubseq x e`
equals the number of `true` entries `e.count true`. -/
theorem length_maskSubseq_eq_count_true {x e : List Bool} (h : x.length = e.length) :
    (maskSubseq x e).length = e.count true := by
  induction x generalizing e with
  | nil =>
    cases e with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b xs ih =>
    cases e with
    | nil => simp at h
    | cons m es =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases m with
      | false => simp [ih h]
      | true => simp [ih h]

/-- Applying an all-`false` mask `List.replicate k false` deletes every bit of `x`. -/
@[simp, grind =]
theorem maskSubseq_replicate_false (x : List Bool) (k : ℕ) :
    maskSubseq x (List.replicate k false) = [] := by
  induction x generalizing k with
  | nil => simp
  | cons b xs ih =>
    cases k with
    | zero => simp
    | succ k => simp [List.replicate_succ, ih k]

/-! ### Bernoulli retention-mask probability weights -/

/-- Bernoulli retention-mask weight $\pi_d(e) = (1 - d)^{|e|_1} d^{|e|_0}$ of a mask `e : List Bool`
at deletion probability `d : ℝ`. -/
def maskProb (d : ℝ) (e : List Bool) : ℝ :=
  (1 - d) ^ (e.count true) * d ^ (e.count false)

/-- Definitional unfolding of `maskProb`. -/
lemma maskProb_def (d : ℝ) (e : List Bool) :
    maskProb d e = (1 - d) ^ (e.count true) * d ^ (e.count false) := by rfl

/-- The empty mask `[]` has probability weight `1`. -/
@[simp, grind =]
theorem maskProb_nil (d : ℝ) : maskProb d [] = 1 := by
  simp [maskProb_def]

/-- Prepending `true` to a mask multiplies its weight by `1 - d`. -/
@[simp, grind =]
theorem maskProb_cons_true (d : ℝ) (e : List Bool) :
    maskProb d (true :: e) = (1 - d) * maskProb d e := by
  have ht : (true :: e).count true = e.count true + 1 := List.count_cons_self
  have hf : (true :: e).count false = e.count false := List.count_cons_of_ne (by decide)
  rw [maskProb_def, maskProb_def, ht, hf, pow_succ']
  ring

/-- Prepending `false` to a mask multiplies its weight by `d`. -/
@[simp, grind =]
theorem maskProb_cons_false (d : ℝ) (e : List Bool) :
    maskProb d (false :: e) = d * maskProb d e := by
  have ht : (false :: e).count true = e.count true := List.count_cons_of_ne (by decide)
  have hf : (false :: e).count false = e.count false + 1 := List.count_cons_self
  rw [maskProb_def, maskProb_def, ht, hf, pow_succ']
  ring

/-- For `d ∈ [0, 1]`, every retention mask `e` has nonnegative weight `0 ≤ maskProb d e`. -/
theorem maskProb_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (e : List Bool) :
    0 ≤ maskProb d e := by
  rw [maskProb_def]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hd1) _) (pow_nonneg hd0 _)

/-- In any Boolean list `e : List Bool`, the number of `false` entries plus the number of `true`
entries equals `e.length`. -/
theorem count_true_add_count_false (e : List Bool) :
    e.count true + e.count false = e.length := by
  induction e with
  | nil => rfl
  | cons b es ih =>
    cases b <;> simp [← ih] <;> omega

/-- For a mask `e : List Bool` of length `n`,
`maskProb d e = (1 - d) ^ (e.count true) * d ^ (n - e.count true)`. -/
theorem maskProb_eq_pow_sub (d : ℝ) {e : List Bool} {n : ℕ} (h : e.length = n) :
    maskProb d e = (1 - d) ^ (e.count true) * d ^ (n - e.count true) := by
  have hcf : e.count false = n - e.count true := by
    have hsum := count_true_add_count_false e
    omega
  rw [maskProb_def, hcf]

/-- Equivalence splitting a length-`(n + 1)` vector into its leading element and length-`n` tail. -/
private def vectorConsEquiv (α : Type*) (n : ℕ) :
    (α × List.Vector α n) ≃ List.Vector α (n + 1) where
  toFun p := p.2.cons p.1
  invFun v := (v.head, v.tail)
  left_inv := fun ⟨a, v⟩ ↦ by simp
  right_inv v := by simp

/-- The retention-mask weights `maskProb d e.1` sum to `1` over all length-`n` masks
`e : List.Vector Bool n`. -/
theorem sum_maskProb_vector (d : ℝ) (n : ℕ) :
    (∑ e : List.Vector Bool n, maskProb d e.1) = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_subsingleton _ List.Vector.nil]
    exact maskProb_nil d
  | succ n ih =>
    rw [← (vectorConsEquiv Bool n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : (∑ v : List.Vector Bool n, maskProb d ((vectorConsEquiv Bool n) (true, v)).1) =
        (1 - d) * ∑ v : List.Vector Bool n, maskProb d v.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ maskProb_cons_true d v.1
    have hfalse : (∑ v : List.Vector Bool n, maskProb d ((vectorConsEquiv Bool n) (false, v)).1) =
        d * ∑ v : List.Vector Bool n, maskProb d v.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ maskProb_cons_false d v.1
    rw [htrue, hfalse, ih]
    ring

/-! ### Retention-mask PMF, deletion word PMF, and the binary deletion channel kernel -/

/-- Probability mass function on length-`k` Boolean retention masks `List.Vector Bool k` with weight
`maskProb d e.1`. -/
def deletionMaskPMF (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (k : ℕ) : PMF (List.Vector Bool k) :=
  PMF.ofFintype (fun e : List.Vector Bool k ↦ ENNReal.ofReal (maskProb d e.1)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ maskProb_nonneg hd0 hd1 e.1,
      sum_maskProb_vector, ENNReal.ofReal_one])

/-- Definitional unfolding of `deletionMaskPMF`. -/
lemma deletionMaskPMF_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (k : ℕ) :
    deletionMaskPMF d hd0 hd1 k =
      PMF.ofFintype (fun e : List.Vector Bool k ↦ ENNReal.ofReal (maskProb d e.1)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ maskProb_nonneg hd0 hd1 e.1,
          sum_maskProb_vector, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `deletionMaskPMF`. -/
@[simp, grind =]
theorem deletionMaskPMF_apply (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (k : ℕ)
    (e : List.Vector Bool k) :
    deletionMaskPMF d hd0 hd1 k e = ENNReal.ofReal (maskProb d e.1) := by rfl

/-- Real-valued pointwise evaluation of `deletionMaskPMF`. -/
@[grind =]
theorem toReal_deletionMaskPMF_apply (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (k : ℕ)
    (e : List.Vector Bool k) :
    (deletionMaskPMF d hd0 hd1 k e).toReal = maskProb d e.1 := by
  rw [deletionMaskPMF_apply, ENNReal.toReal_ofReal (maskProb_nonneg hd0 hd1 e.1)]

/-- Output distribution $W_d(\cdot \mid x) \in \mathrm{PMF}(\mathcal{Y}_n)$ of the binary deletion
channel with deletion probability `d ∈ [0, 1]` on an input word `x : List Bool` of length
`x.length ≤ n`. -/
def deletionWordPMF (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) (x : List Bool)
    (hx : x.length ≤ n) : PMF (BoundedBitWord n) :=
  (deletionMaskPMF d hd0 hd1 x.length).map
    (fun e ↦ ⟨maskSubseq x e.1, (length_maskSubseq_le x e.1).trans hx⟩)

/-- Definitional unfolding of `deletionWordPMF`. -/
lemma deletionWordPMF_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) (x : List Bool)
    (hx : x.length ≤ n) :
    deletionWordPMF d hd0 hd1 n x hx =
      (deletionMaskPMF d hd0 hd1 x.length).map
        (fun e ↦ ⟨maskSubseq x e.1, (length_maskSubseq_le x e.1).trans hx⟩) := by rfl

private lemma toReal_pmf_map_apply {α β : Type*} [Fintype α] [DecidableEq β] (p : PMF α)
    (f : α → β) (b : β) :
    (p.map f b).toReal = ∑ a : α, if f a = b then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b
  · simp [h]
  · have h' : ¬(b = f a) := fun hba ↦ h hba.symm
    simp [h, h']

private lemma sum_toReal_pmf_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    (∑ b : β, (p.map f b).toReal * g b) = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  simp_rw [toReal_pmf_map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro h; exact False.elim (h (Finset.mem_univ (f a)))

/-- Real-valued transition probability $W_d(y \mid x) = \sum_{e : x_e = y} \pi_d(e)$ of
`deletionWordPMF`. -/
@[simp, grind =]
theorem toReal_deletionWordPMF_apply (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ)
    (x : List Bool) (hx : x.length ≤ n) (y : BoundedBitWord n) :
    (deletionWordPMF d hd0 hd1 n x hx y).toReal =
      ∑ e : List.Vector Bool x.length, if maskSubseq x e.1 = y.1 then maskProb d e.1 else 0 := by
  rw [deletionWordPMF_def, toReal_pmf_map_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Subtype.ext_iff, toReal_deletionMaskPMF_apply]

/-- The length-`n` binary deletion channel $W_{d,n} : \{0, 1\}^n \to \mathrm{PMF}(\mathcal{Y}_n)$
as a `DiscreteChannel (List.Vector Bool n) (BoundedBitWord n)`. -/
def deletionChannel (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    DiscreteChannel (List.Vector Bool n) (BoundedBitWord n) :=
  fun x ↦ deletionWordPMF d hd0 hd1 n x.1 x.2.le

/-- Definitional unfolding of `deletionChannel`. -/
lemma deletionChannel_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    deletionChannel d hd0 hd1 n = fun x ↦ deletionWordPMF d hd0 hd1 n x.1 x.2.le := by rfl

/-- Evaluating `deletionChannel d hd0 hd1 n` at an input vector `x` gives
`deletionWordPMF d hd0 hd1 n x.1 x.2.le`. -/
@[simp, grind =]
theorem deletionChannel_apply (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ)
    (x : List.Vector Bool n) :
    deletionChannel d hd0 hd1 n x = deletionWordPMF d hd0 hd1 n x.1 x.2.le := by rfl

/-! ### Empty-word kernel, length-embedding invariance, prepending recursion, and expected length -/

/-- On the empty input word `[]`, `deletionWordPMF` is the Dirac mass at `BoundedBitWord.nil n`. -/
@[simp, grind =]
theorem deletionWordPMF_nil (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ)
    (hx : ([] : List Bool).length ≤ n) :
    deletionWordPMF d hd0 hd1 n [] hx = PMF.pure (BoundedBitWord.nil n) := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((deletionWordPMF d hd0 hd1 n [] hx).apply_ne_top y)
    ((PMF.pure (BoundedBitWord.nil n)).apply_ne_top y)).mp
  rw [toReal_deletionWordPMF_apply]
  change (∑ e : List.Vector Bool 0, if maskSubseq [] e.1 = y.1 then maskProb d e.1 else 0) = _
  rw [Fintype.sum_subsingleton _ List.Vector.nil, PMF.pure_apply]
  have hnil : (List.Vector.nil : List.Vector Bool 0).1 = [] := rfl
  rw [hnil, maskSubseq_nil_left, maskProb_nil]
  by_cases hy : y = BoundedBitWord.nil n
  · subst hy; simp
  · have hy' : ¬(([] : List Bool) = y.1) := fun h ↦ hy (Subtype.ext h.symm)
    simp [hy, hy']

/-- Pushing `deletionWordPMF d hd0 hd1 k x hx` forward along `BoundedBitWord.castLE hkn` gives
`deletionWordPMF d hd0 hd1 n x (hx.trans hkn)`. -/
@[simp, grind =]
theorem deletionWordPMF_map_castLE (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {k n : ℕ} (hkn : k ≤ n)
    (x : List Bool) (hx : x.length ≤ k) :
    (deletionWordPMF d hd0 hd1 k x hx).map (BoundedBitWord.castLE hkn) =
      deletionWordPMF d hd0 hd1 n x (hx.trans hkn) := by
  rw [deletionWordPMF_def, deletionWordPMF_def, PMF.map_comp]
  rfl

/-- Pointwise evaluation of `(deletionWordPMF ...).map (BoundedBitWord.castLE hkn)` coincides with
`deletionWordPMF` at the larger length bound. -/
theorem toReal_map_castLE_deletionWordPMF (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {k n : ℕ}
    (hkn : k ≤ n) (x : List Bool) (hx : x.length ≤ k) (y : BoundedBitWord n) :
    ((deletionWordPMF d hd0 hd1 k x hx).map (BoundedBitWord.castLE hkn) y).toReal =
      (deletionWordPMF d hd0 hd1 n x (hx.trans hkn) y).toReal := by
  rw [deletionWordPMF_map_castLE]

/-- **One-step prepending recursion for the binary deletion channel**:
$W_d(\cdot \mid cx) = d\,(\iota_{n,n+1})_\# W_d(\cdot \mid x) +
(1-d)\,(\mathrm{cons}_c)_\# W_d(\cdot \mid x)$. -/
theorem toReal_deletionWordPMF_cons (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ)
    (c : Bool) (x : List Bool) (hx : x.length ≤ n) (hcx : (c :: x).length ≤ n + 1)
    (y : BoundedBitWord (n + 1)) :
    (deletionWordPMF d hd0 hd1 (n + 1) (c :: x) hcx y).toReal =
      d * ((deletionWordPMF d hd0 hd1 n x hx).map
        (BoundedBitWord.castLE (Nat.le_succ n)) y).toReal +
      (1 - d) * ((deletionWordPMF d hd0 hd1 n x hx).map
        (BoundedBitWord.cons c) y).toReal := by
  have hcast : ((deletionWordPMF d hd0 hd1 n x hx).map
      (BoundedBitWord.castLE (Nat.le_succ n)) y).toReal =
      ∑ e : List.Vector Bool x.length, if maskSubseq x e.1 = y.1 then maskProb d e.1 else 0 := by
    rw [deletionWordPMF_map_castLE, toReal_deletionWordPMF_apply]
  have hcons : ((deletionWordPMF d hd0 hd1 n x hx).map (BoundedBitWord.cons c) y).toReal =
      ∑ e : List.Vector Bool x.length,
        if c :: maskSubseq x e.1 = y.1 then maskProb d e.1 else 0 := by
    rw [deletionWordPMF_def, PMF.map_comp, toReal_pmf_map_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Function.comp_apply, Subtype.ext_iff, BoundedBitWord.val_cons,
      toReal_deletionMaskPMF_apply]
  rw [toReal_deletionWordPMF_apply, hcast, hcons]
  change (∑ e : List.Vector Bool (x.length + 1),
      if maskSubseq (c :: x) e.1 = y.1 then maskProb d e.1 else 0) = _
  rw [← (vectorConsEquiv Bool x.length).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hval : ((vectorConsEquiv Bool x.length) (false, e)).1 = false :: e.1 := rfl
    rw [hval, maskSubseq_cons_false, maskProb_cons_false]
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hval : ((vectorConsEquiv Bool x.length) (true, e)).1 = true :: e.1 := rfl
    rw [hval, maskSubseq_cons_true, maskProb_cons_true]
    split_ifs <;> ring

/-- **Expectation prepending recursion for the binary deletion channel**:
$\mathbb{E}_{Y \sim W_d(\cdot \mid cx)}[f(Y)] = d\,\mathbb{E}_{Y \sim W_d(\cdot \mid x)}[f(Y)] +
(1 - d)\,\mathbb{E}_{Y \sim W_d(\cdot \mid x)}[f(cY)]$. -/
theorem sum_toReal_deletionWordPMF_cons (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ)
    (c : Bool) (x : List Bool) (hx : x.length ≤ n) (hcx : (c :: x).length ≤ n + 1)
    (f : List Bool → ℝ) :
    (∑ y : BoundedBitWord (n + 1),
        (deletionWordPMF d hd0 hd1 (n + 1) (c :: x) hcx y).toReal * f y.1) =
      d * (∑ y : BoundedBitWord n,
        (deletionWordPMF d hd0 hd1 n x hx y).toReal * f y.1) +
      (1 - d) * (∑ y : BoundedBitWord n,
        (deletionWordPMF d hd0 hd1 n x hx y).toReal * f (c :: y.1)) := by
  simp_rw [toReal_deletionWordPMF_cons d hd0 hd1 n c x hx hcx, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  have h1 := sum_toReal_pmf_map_mul (deletionWordPMF d hd0 hd1 n x hx)
    (BoundedBitWord.castLE (Nat.le_succ n)) (fun y ↦ f y.1)
  have h2 := sum_toReal_pmf_map_mul (deletionWordPMF d hd0 hd1 n x hx)
    (BoundedBitWord.cons c) (fun y ↦ f y.1)
  rw [h1, h2]
  rfl

/-- **Expected output length of the binary deletion channel**:
$\mathbb{E}_{Y \sim W_d(\cdot \mid x)}[|Y|] = (1 - d)|x|$. -/
theorem deletionWordPMF_expected_length (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ)
    (x : List Bool) (hx : x.length ≤ n) :
    (∑ y : BoundedBitWord n,
        (deletionWordPMF d hd0 hd1 n x hx y).toReal * (y.1.length : ℝ)) =
      (1 - d) * (x.length : ℝ) := by
  induction x generalizing n with
  | nil =>
    rw [deletionWordPMF_nil, Fintype.sum_eq_single (BoundedBitWord.nil n)]
    · simp
    · intro y hy; simp [PMF.pure_apply, hy]
  | cons c xs ih =>
    cases n with
    | zero => simp at hx
    | succ m =>
      have hxs : xs.length ≤ m := Nat.le_of_succ_le_succ hx
      rw [sum_toReal_deletionWordPMF_cons d hd0 hd1 m c xs hxs hx
        (fun l : List Bool ↦ (l.length : ℝ))]
      have hcons_len : (∑ y : BoundedBitWord m,
          (deletionWordPMF d hd0 hd1 m xs hxs y).toReal * ((c :: y.1).length : ℝ)) =
          (∑ y : BoundedBitWord m,
            (deletionWordPMF d hd0 hd1 m xs hxs y).toReal * (y.1.length : ℝ)) + 1 := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          Finset.sum_add_distrib, (deletionWordPMF d hd0 hd1 m xs hxs).sum_toReal_eq_one]
      rw [hcons_len, ih m hxs, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

/-- At complete deletion `d = 1`, `deletionWordPMF` collapses to the Dirac point mass at
`BoundedBitWord.nil n`. -/
@[simp, grind =]
theorem deletionWordPMF_one (n : ℕ) (x : List Bool) (hx : x.length ≤ n) :
    deletionWordPMF 1 zero_le_one le_rfl n x hx = PMF.pure (BoundedBitWord.nil n) := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff'
    ((deletionWordPMF 1 zero_le_one le_rfl n x hx).apply_ne_top y)
    ((PMF.pure (BoundedBitWord.nil n)).apply_ne_top y)).mp
  rw [toReal_deletionWordPMF_apply]
  let e₀ : List.Vector Bool x.length := ⟨List.replicate x.length false, List.length_replicate⟩
  rw [Finset.sum_eq_single e₀]
  · have he₀_true : e₀.1.count true = 0 := by
      change (List.replicate x.length false).count true = 0
      rw [List.count_replicate]
      rfl
    have hprob : maskProb 1 e₀.1 = 1 := by
      rw [maskProb_def, he₀_true]; simp
    have hsub : maskSubseq x e₀.1 = [] := maskSubseq_replicate_false x x.length
    rw [hsub, hprob, PMF.pure_apply]
    by_cases hy : y = BoundedBitWord.nil n
    · subst hy; simp
    · have hy' : ¬(([] : List Bool) = y.1) := fun h ↦ hy (Subtype.ext h.symm)
      simp [hy, hy']
  · intro e _ he
    have hcount_pos : 0 < e.1.count true := by
      by_contra h0
      rw [Nat.not_lt, Nat.le_zero, List.count_eq_zero] at h0
      apply he
      apply Subtype.ext
      refine List.ext_getElem (e.2.trans e₀.2.symm) fun i hi₁ hi₂ ↦ ?_
      have hmem : e.1[i] ∈ e.1 := List.getElem_mem hi₁
      cases hbit : e.1[i] with
      | false =>
        change false = (List.replicate x.length false)[i]
        rw [List.getElem_replicate]
      | true => exact False.elim (h0 (hbit ▸ hmem))
    have hprob0 : maskProb 1 e.1 = 0 := by
      rw [maskProb_def, sub_self, zero_pow hcount_pos.ne', zero_mul]
    rw [hprob0, ite_self]
  · intro h; exact False.elim (h (Finset.mem_univ e₀))

/-! ### Deletion channel fragmentation and two-stage cascade composition -/

/-- **Pointwise two-stage composition of binary deletion channels**:
for $0 \le d_0 < 1$, $d_0 \le d \le 1$, and $\alpha = (d - d_0)/(1 - d_0)$,
$W_d(y \mid x) = \sum_{z \in \mathcal{Y}_n} W_\alpha(z \mid x)\,W_{d_0}(y \mid z)$. -/
theorem toReal_deletionWordPMF_composition {d₀ d : ℝ} (hd0_nonneg : 0 ≤ d₀) (hd0_lt : d₀ < 1)
    (hdd0 : d₀ ≤ d) (hd1 : d ≤ 1)
    (hα0 : 0 ≤ (d - d₀) / (1 - d₀)) (hα1 : (d - d₀) / (1 - d₀) ≤ 1)
    (n : ℕ) (x : List Bool) (hx : x.length ≤ n) (y : BoundedBitWord n) :
    (deletionWordPMF d (hd0_nonneg.trans hdd0) hd1 n x hx y).toReal =
      ∑ z : BoundedBitWord n,
        (deletionWordPMF ((d - d₀) / (1 - d₀)) hα0 hα1 n x hx z).toReal *
          (deletionWordPMF d₀ hd0_nonneg hd0_lt.le n z.1 z.2 y).toReal := by
  have h1d0 : 1 - d₀ ≠ 0 := sub_ne_zero.mpr hd0_lt.ne'
  induction x generalizing n with
  | nil =>
    rw [deletionWordPMF_nil ((d - d₀) / (1 - d₀)) hα0 hα1 n hx,
      Fintype.sum_eq_single (BoundedBitWord.nil n)]
    · simp [PMF.pure_apply, deletionWordPMF_nil]
    · intro z hz; simp [PMF.pure_apply, hz]
  | cons c xs ih =>
    cases n with
    | zero => simp at hx
    | succ m =>
      have hxs : xs.length ≤ m := Nat.le_of_succ_le_succ hx
      let F : List Bool → ℝ := fun zl ↦
        if hzl : zl.length ≤ m + 1 then
          (deletionWordPMF d₀ hd0_nonneg hd0_lt.le (m + 1) zl hzl y).toReal
        else 0
      have hRHS : (∑ z : BoundedBitWord (m + 1),
          (deletionWordPMF ((d - d₀) / (1 - d₀)) hα0 hα1 (m + 1) (c :: xs) hx z).toReal *
            (deletionWordPMF d₀ hd0_nonneg hd0_lt.le (m + 1) z.1 z.2 y).toReal) =
          ∑ z : BoundedBitWord (m + 1),
            (deletionWordPMF ((d - d₀) / (1 - d₀)) hα0 hα1 (m + 1) (c :: xs) hx z).toReal *
              F z.1 :=
        Finset.sum_congr rfl fun z _ ↦ by simp [F, z.2]
      rw [hRHS, sum_toReal_deletionWordPMF_cons ((d - d₀) / (1 - d₀)) hα0 hα1 m c xs hxs hx F]
      have hF_base : ∀ z : BoundedBitWord m,
          F z.1 = ((deletionWordPMF d₀ hd0_nonneg hd0_lt.le m z.1 z.2).map
            (BoundedBitWord.castLE (Nat.le_succ m)) y).toReal := fun z ↦ by
        have hzm : z.1.length ≤ m + 1 := z.2.trans (Nat.le_succ m)
        dsimp [F]
        simp only [hzm, ↓reduceDIte, deletionWordPMF_map_castLE]
      have hF_cons : ∀ z : BoundedBitWord m,
          F (c :: z.1) =
            d₀ * ((deletionWordPMF d₀ hd0_nonneg hd0_lt.le m z.1 z.2).map
              (BoundedBitWord.castLE (Nat.le_succ m)) y).toReal +
            (1 - d₀) * ((deletionWordPMF d₀ hd0_nonneg hd0_lt.le m z.1 z.2).map
              (BoundedBitWord.cons c) y).toReal := fun z ↦ by
        have hczm : (c :: z.1).length ≤ m + 1 := Nat.succ_le_succ z.2
        change (if hzl : (c :: z.1).length ≤ m + 1 then
            (deletionWordPMF d₀ hd0_nonneg hd0_lt.le (m + 1) (c :: z.1) hzl y).toReal else 0) = _
        simp only [hczm, ↓reduceDIte]
        exact toReal_deletionWordPMF_cons d₀ hd0_nonneg hd0_lt.le m c z.1 z.2 hczm y
      have hmap_sum : ∀ g : BoundedBitWord m → BoundedBitWord (m + 1),
          (∑ z : BoundedBitWord m,
            (deletionWordPMF ((d - d₀) / (1 - d₀)) hα0 hα1 m xs hxs z).toReal *
              ((deletionWordPMF d₀ hd0_nonneg hd0_lt.le m z.1 z.2).map g y).toReal) =
            ((deletionWordPMF d (hd0_nonneg.trans hdd0) hd1 m xs hxs).map g y).toReal := fun g ↦ by
        simp_rw [toReal_pmf_map_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hgw : g w = y
        · simp only [hgw, ↓reduceIte]
          exact (ih m hxs w).symm
        · simp [hgw]
      simp_rw [hF_base, hF_cons, mul_add, Finset.sum_add_distrib, mul_left_comm _ d₀,
        mul_left_comm _ (1 - d₀), ← Finset.mul_sum,
        hmap_sum (BoundedBitWord.castLE (Nat.le_succ m)), hmap_sum (BoundedBitWord.cons c)]
      rw [toReal_deletionWordPMF_cons d (hd0_nonneg.trans hdd0) hd1 m c xs hxs hx y]
      field_simp [h1d0]
      ring

/-- **Monadic cascade composition of binary deletion channels**:
passing `x` through `deletionWordPMF α` and binding with `deletionWordPMF d₀` yields
`deletionWordPMF d`. -/
theorem deletionWordPMF_bind_composition {d₀ d : ℝ} (hd0_nonneg : 0 ≤ d₀) (hd0_lt : d₀ < 1)
    (hdd0 : d₀ ≤ d) (hd1 : d ≤ 1)
    (hα0 : 0 ≤ (d - d₀) / (1 - d₀)) (hα1 : (d - d₀) / (1 - d₀) ≤ 1)
    (n : ℕ) (x : List Bool) (hx : x.length ≤ n) :
    (deletionWordPMF ((d - d₀) / (1 - d₀)) hα0 hα1 n x hx).bind
        (fun z ↦ deletionWordPMF d₀ hd0_nonneg hd0_lt.le n z.1 z.2) =
      deletionWordPMF d (hd0_nonneg.trans hdd0) hd1 n x hx := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff'
    (((deletionWordPMF _ hα0 hα1 n x hx).bind _).apply_ne_top y)
    ((deletionWordPMF d (hd0_nonneg.trans hdd0) hd1 n x hx).apply_ne_top y)).mp
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top
      ((deletionWordPMF _ hα0 hα1 n x hx).apply_ne_top z)
      ((deletionWordPMF d₀ hd0_nonneg hd0_lt.le n z.1 z.2).apply_ne_top y),
    toReal_deletionWordPMF_composition hd0_nonneg hd0_lt hdd0 hd1 hα0 hα1 n x hx y]
  exact Finset.sum_congr rfl fun z _ ↦ ENNReal.toReal_mul

/-- Expected length of the intermediate word $Z \sim W_\alpha(\cdot \mid x)$ in the two-stage
fragmentation equals $\frac{1 - d}{1 - d_0} |x|$. -/
theorem deletionWordPMF_thinning_expected_length {d₀ d : ℝ} (hd0_lt : d₀ < 1)
    (hα0 : 0 ≤ (d - d₀) / (1 - d₀)) (hα1 : (d - d₀) / (1 - d₀) ≤ 1)
    (n : ℕ) (x : List Bool) (hx : x.length ≤ n) :
    (∑ z : BoundedBitWord n,
        (deletionWordPMF ((d - d₀) / (1 - d₀)) hα0 hα1 n x hx z).toReal * (z.1.length : ℝ)) =
      ((1 - d) / (1 - d₀)) * (x.length : ℝ) := by
  rw [deletionWordPMF_expected_length]
  have h1d0 : 1 - d₀ ≠ 0 := sub_ne_zero.mpr hd0_lt.ne'
  congr 1
  field_simp [h1d0]
  ring

/-! ### Operational deletion block codes, achievable rates, and operational capacity -/

/-- A deterministic length-`n` block code with `M` messages for the binary deletion channel,
consisting of an encoder `Fin M → List.Vector Bool n` and a variable-length decoder
`BoundedBitWord n → Fin M`. -/
@[ext]
structure DeletionBlockCode (n M : ℕ) where
  /-- Deterministic block encoder mapping each message index `m : Fin M` to a length-`n` binary
  input word. -/
  encoder : Fin M → List.Vector Bool n
  /-- Deterministic block decoder mapping each received word `y : BoundedBitWord n` of length at
  most `n` to a decoded message index `Fin M`. -/
  decoder : BoundedBitWord n → Fin M

/-- Probability of decoding error when message `m : Fin M` is transmitted using deletion block code
`C` across the binary deletion channel at deletion probability `d ∈ [0, 1]`. -/
def deletionWordError (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) (m : Fin M) : ℝ :=
  ∑ y : BoundedBitWord n,
    if C.decoder y ≠ m then (deletionChannel d hd0 hd1 n (C.encoder m) y).toReal else 0

/-- Definitional unfolding of `deletionWordError`. -/
lemma deletionWordError_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) (m : Fin M) :
    deletionWordError d hd0 hd1 C m =
      ∑ y : BoundedBitWord n,
        if C.decoder y ≠ m then (deletionChannel d hd0 hd1 n (C.encoder m) y).toReal else 0 := by
  rfl

/-- Every per-message deletion decoding error probability is nonnegative. -/
theorem deletionWordError_nonneg (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) (m : Fin M) :
    0 ≤ deletionWordError d hd0 hd1 C m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Every per-message deletion decoding error probability is at most `1`. -/
theorem deletionWordError_le_one (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) (m : Fin M) :
    deletionWordError d hd0 hd1 C m ≤ 1 := by
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
    (PMF.sum_toReal_eq_one (deletionChannel d hd0 hd1 n (C.encoder m)))
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Uniform-message average decoding error probability
$P_e(\mathcal{C}, d) = \frac{1}{M} \sum_{m=1}^M P_e(m; \mathcal{C}, d)$ for a deletion block code
`C : DeletionBlockCode n M`. -/
def deletionAvgError (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) : ℝ :=
  (∑ m : Fin M, deletionWordError d hd0 hd1 C m) / (M : ℝ)

/-- Definitional unfolding of `deletionAvgError`. -/
lemma deletionAvgError_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) :
    deletionAvgError d hd0 hd1 C =
      (∑ m : Fin M, deletionWordError d hd0 hd1 C m) / (M : ℝ) := by rfl

/-- When `0 < M`, the uniform-message average decoding error `deletionAvgError` is nonnegative. -/
theorem deletionAvgError_nonneg (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) (hM : 0 < M) :
    0 ≤ deletionAvgError d hd0 hd1 C := by
  rw [deletionAvgError]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ deletionWordError_nonneg d hd0 hd1 C m)
    (Nat.cast_pos.mpr hM).le

/-- When `0 < M`, the uniform-message average decoding error `deletionAvgError` is at most `1`. -/
theorem deletionAvgError_le_one (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {n M : ℕ}
    (C : DeletionBlockCode n M) (hM : 0 < M) :
    deletionAvgError d hd0 hd1 C ≤ 1 := by
  rw [deletionAvgError, div_le_iff₀ (Nat.cast_pos.mpr hM), one_mul]
  calc ∑ m : Fin M, deletionWordError d hd0 hd1 C m
      ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ deletionWordError_le_one d hd0 hd1 C m
    _ = (M : ℝ) := by simp

/-- Block code rate $R_n(M) = \frac{\log M}{n \log 2}$ (in bits per input symbol) of an `(n, M)`
deletion block code. -/
def deletionCodeRate (n M : ℕ) : ℝ :=
  Real.log (M : ℝ) / ((n : ℝ) * Real.log 2)

/-- Definitional unfolding of `deletionCodeRate`. -/
lemma deletionCodeRate_def (n M : ℕ) :
    deletionCodeRate n M = Real.log (M : ℝ) / ((n : ℝ) * Real.log 2) := by rfl

/-- A single-message code (`M = 1`) has block rate `0`. -/
@[simp, grind =]
theorem deletionCodeRate_one (n : ℕ) : deletionCodeRate n 1 = 0 := by
  simp [deletionCodeRate_def]

/-- A communication rate `R : ℝ` is achievable for the binary deletion channel at deletion
probability `d ∈ [0, 1]` if `0 ≤ R` and there exist block codes `C n : DeletionBlockCode n (M n)`
with `1 ≤ M n` for all `n ≥ 1`, `deletionAvgError d hd0 hd1 (C n) → 0`, and
`deletionCodeRate n (M n) → R` as `n → ∞`. -/
def IsAchievableDeletionRate (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, DeletionBlockCode n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n) ∧
      Filter.Tendsto (fun n ↦ deletionAvgError d hd0 hd1 (C n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ deletionCodeRate n (M n)) Filter.atTop (nhds R)

/-- Definitional unfolding of `IsAchievableDeletionRate`. -/
lemma isAchievableDeletionRate_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (R : ℝ) :
    IsAchievableDeletionRate d hd0 hd1 R =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, DeletionBlockCode n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n) ∧
          Filter.Tendsto (fun n ↦ deletionAvgError d hd0 hd1 (C n)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun n ↦ deletionCodeRate n (M n)) Filter.atTop (nhds R)) := by rfl

/-- Equivalence characterization of `IsAchievableDeletionRate`. -/
@[grind =]
theorem isAchievableDeletionRate_iff {d : ℝ} {hd0 : 0 ≤ d} {hd1 : d ≤ 1} {R : ℝ} :
    IsAchievableDeletionRate d hd0 hd1 R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, DeletionBlockCode n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n) ∧
          Filter.Tendsto (fun n ↦ deletionAvgError d hd0 hd1 (C n)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun n ↦ deletionCodeRate n (M n)) Filter.atTop (nhds R) := by
  rfl

/-- Zero rate `R = 0` is achievable for the binary deletion channel at every `d ∈ [0, 1]` via the
trivial single-message codes `M n = 1`. -/
theorem isAchievableDeletionRate_zero (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    IsAchievableDeletionRate d hd0 hd1 0 := by
  let C : ∀ n, DeletionBlockCode n 1 := fun n ↦
    { encoder := fun _ ↦ List.Vector.replicate n false
      decoder := fun _ ↦ 0 }
  refine ⟨le_rfl, fun _ ↦ 1, C, fun _ _ ↦ le_rfl, ?_, ?_⟩
  · have herr0 : ∀ n, deletionAvgError d hd0 hd1 (C n) = 0 := fun n ↦ by
      rw [deletionAvgError, Finset.sum_eq_zero fun m _ ↦ ?_, zero_div]
      rw [deletionWordError_def]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [Subsingleton.elim ((C n).decoder y) m]
    simp_rw [herr0]
    exact tendsto_const_nhds
  · simp_rw [deletionCodeRate_one]
    exact tendsto_const_nhds

/-- Operational capacity $C(d) = \sup\{R \in \mathbb{R} : \mathrm{IsAchievableDeletionRate}\,d\,R\}$
of the binary deletion channel at deletion probability `d ∈ [0, 1]`. -/
def deletionCapacity (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : ℝ :=
  sSup {R : ℝ | IsAchievableDeletionRate d hd0 hd1 R}

/-- Definitional unfolding of `deletionCapacity`. -/
lemma deletionCapacity_def (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    deletionCapacity d hd0 hd1 = sSup {R : ℝ | IsAchievableDeletionRate d hd0 hd1 R} := by rfl

end PaperLib.InformationTheory

end
