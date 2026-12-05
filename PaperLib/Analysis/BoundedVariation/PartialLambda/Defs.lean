module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Topology.Defs.Filter

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Bivariate Generalized $\Lambda$-Variation and Partial Bounded Variation

Paper-independent foundational definitions and structural theorems for bivariate generalized
$\Lambda$-variation, partial $\Lambda$-variation, and Hardy variation on $[0, 2\pi]^2$, proved
under standard Lean axioms. Corresponds 1-to-1.
-/

public section
namespace PartialLambdaBV
open scoped ENNReal Topology
noncomputable section

/-! ### $2\pi$-biperiodicity and interval / rectangle differences -/

/-- A function `f : ℝ → ℝ → ℝ` is $2\pi$-biperiodic if it has period $2\pi$ in each coordinate. -/
def IsBiPeriodic2Pi (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, f (x + 2 * Real.pi) y = f x y) ∧ (∀ x y, f x (y + 2 * Real.pi) = f x y)

theorem isBiPeriodic2Pi_def (f : ℝ → ℝ → ℝ) : IsBiPeriodic2Pi f ↔
    (∀ x y, f (x + 2 * Real.pi) y = f x y) ∧ (∀ x y, f x (y + 2 * Real.pi) = f x y) := Iff.rfl

theorem IsBiPeriodic2Pi.periodic_fst {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f) (y : ℝ) :
    Function.Periodic (fun x ↦ f x y) (2 * Real.pi) := fun x ↦ hf.1 x y

theorem IsBiPeriodic2Pi.periodic_snd {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f) (x : ℝ) :
    Function.Periodic (f x) (2 * Real.pi) := fun y ↦ hf.2 x y

theorem IsBiPeriodic2Pi.add_zsmul_two_pi_left {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f)
    (x y : ℝ) (k : ℤ) : f (x + k • (2 * Real.pi)) y = f x y := (hf.periodic_fst y).zsmul k x

theorem IsBiPeriodic2Pi.add_zsmul_two_pi_right {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f)
    (x y : ℝ) (l : ℤ) : f x (y + l • (2 * Real.pi)) = f x y := (hf.periodic_snd x).zsmul l y

theorem IsBiPeriodic2Pi.add_zsmul_two_pi {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f)
    (x y : ℝ) (k l : ℤ) : f (x + k • (2 * Real.pi)) (y + l • (2 * Real.pi)) = f x y := by
  rw [hf.add_zsmul_two_pi_left, hf.add_zsmul_two_pi_right]

theorem IsBiPeriodic2Pi.add_int_mul_two_pi_left {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f)
    (x y : ℝ) (k : ℤ) : f (x + (k : ℝ) * (2 * Real.pi)) y = f x y := by
  simpa only [zsmul_eq_mul] using hf.add_zsmul_two_pi_left x y k

theorem IsBiPeriodic2Pi.add_int_mul_two_pi_right {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f)
    (x y : ℝ) (l : ℤ) : f x (y + (l : ℝ) * (2 * Real.pi)) = f x y := by
  simpa only [zsmul_eq_mul] using hf.add_zsmul_two_pi_right x y l

theorem IsBiPeriodic2Pi.add_int_mul_two_pi {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f) (x y : ℝ)
    (k l : ℤ) : f (x + (k : ℝ) * (2 * Real.pi)) (y + (l : ℝ) * (2 * Real.pi)) = f x y := by
  simpa only [zsmul_eq_mul] using hf.add_zsmul_two_pi x y k l

/-- First-coordinate interval difference `f(I, y) = f b y - f a y` for `I = (a, b)`. -/
def intervalDiffX (f : ℝ → ℝ → ℝ) (a b y : ℝ) : ℝ := f b y - f a y

/-- Second-coordinate interval difference `f(x, J) = f x d - f x c` for `J = (c, d)`. -/
def intervalDiffY (f : ℝ → ℝ → ℝ) (x c d : ℝ) : ℝ := f x d - f x c

/-- Mixed rectangle difference `f(I, J) = f a c - f a d - f b c + f b d`. -/
def rectDiff (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : ℝ := f a c - f a d - f b c + f b d

theorem intervalDiffX_def (f : ℝ → ℝ → ℝ) (a b y : ℝ) :
    intervalDiffX f a b y = f b y - f a y := by rfl

theorem intervalDiffY_def (f : ℝ → ℝ → ℝ) (x c d : ℝ) :
    intervalDiffY f x c d = f x d - f x c := by rfl

theorem rectDiff_def (f : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    rectDiff f a b c d = f a c - f a d - f b c + f b d := by rfl

@[simp] theorem intervalDiffX_self (f : ℝ → ℝ → ℝ) (a y : ℝ) :
    intervalDiffX f a a y = 0 := by simp [intervalDiffX_def]

@[simp] theorem intervalDiffY_self (f : ℝ → ℝ → ℝ) (x c : ℝ) :
    intervalDiffY f x c c = 0 := by simp [intervalDiffY_def]

@[simp] theorem rectDiff_self_left (f : ℝ → ℝ → ℝ) (a c d : ℝ) :
    rectDiff f a a c d = 0 := by simp [rectDiff_def]

@[simp] theorem rectDiff_self_right (f : ℝ → ℝ → ℝ) (a b c : ℝ) :
    rectDiff f a b c c = 0 := by simp [rectDiff_def]

@[simp] theorem intervalDiffX_add (f g : ℝ → ℝ → ℝ) (a b y : ℝ) :
    intervalDiffX (f + g) a b y = intervalDiffX f a b y + intervalDiffX g a b y := by
  simp [intervalDiffX_def]; ring

@[simp] theorem intervalDiffY_add (f g : ℝ → ℝ → ℝ) (x c d : ℝ) :
    intervalDiffY (f + g) x c d = intervalDiffY f x c d + intervalDiffY g x c d := by
  simp [intervalDiffY_def]; ring

@[simp] theorem rectDiff_add (f g : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    rectDiff (f + g) a b c d = rectDiff f a b c d + rectDiff g a b c d := by
  simp [rectDiff_def]; ring

@[simp] theorem intervalDiffX_smul (c : ℝ) (f : ℝ → ℝ → ℝ) (a b y : ℝ) :
    intervalDiffX (fun x y ↦ c * f x y) a b y = c * intervalDiffX f a b y := by
  simp [intervalDiffX_def]; ring

@[simp] theorem intervalDiffY_smul (r : ℝ) (f : ℝ → ℝ → ℝ) (x c d : ℝ) :
    intervalDiffY (fun x y ↦ r * f x y) x c d = r * intervalDiffY f x c d := by
  simp [intervalDiffY_def]; ring

@[simp] theorem rectDiff_smul (r : ℝ) (f : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    rectDiff (fun x y ↦ r * f x y) a b c d = r * rectDiff f a b c d := by
  simp [rectDiff_def]; ring

theorem rectDiff_eq_sub_intervalDiffX (f : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    rectDiff f a b c d = intervalDiffX f a b d - intervalDiffX f a b c := by
  simp only [rectDiff_def, intervalDiffX_def]; ring

theorem rectDiff_eq_sub_intervalDiffY (f : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    rectDiff f a b c d = intervalDiffY f b c d - intervalDiffY f a c d := by
  simp only [rectDiff_def, intervalDiffY_def]; ring

theorem abs_rectDiff_le_intervalDiffX (f : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    |rectDiff f a b c d| ≤ |intervalDiffX f a b c| + |intervalDiffX f a b d| := by
  rw [rectDiff_eq_sub_intervalDiffX, add_comm]; exact abs_sub _ _

theorem abs_rectDiff_le_intervalDiffY (f : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    |rectDiff f a b c d| ≤ |intervalDiffY f a c d| + |intervalDiffY f b c d| := by
  rw [rectDiff_eq_sub_intervalDiffY, add_comm]; exact abs_sub _ _

/-! ### Collections of nonoverlapping subintervals of `[a, b]` and `[0, 2π]` -/

/-- A finite collection of `m` pairwise nonoverlapping open subintervals `(left i, right i)`
contained in `[a, b]`, ordered arbitrarily. -/
@[ext]
structure NonoverlappingIntervals (a b : ℝ) (m : ℕ) where
  /-- Left endpoints of the `m` open subintervals. -/
  left : Fin m → ℝ
  /-- Right endpoints of the `m` open subintervals. -/
  right : Fin m → ℝ
  /-- Every left endpoint is at least `a`. -/
  lower_le_left : ∀ i, a ≤ left i
  /-- Each interval is nondegenerate (`left i < right i`). -/
  left_lt_right : ∀ i, left i < right i
  /-- Every right endpoint is at most `b`. -/
  right_le_upper : ∀ i, right i ≤ b
  /-- Distinct subintervals have disjoint open interiors. -/
  pairwise_disjoint : Pairwise fun i j ↦
    Disjoint (Set.Ioo (left i) (right i)) (Set.Ioo (left j) (right j))

namespace NonoverlappingIntervals

/-- Empty collection of zero open subintervals of `[a, b]`. -/
def empty {a b : ℝ} : NonoverlappingIntervals a b 0 where
  left := Fin.elim0; right := Fin.elim0; lower_le_left i := i.elim0
  left_lt_right i := i.elim0; right_le_upper i := i.elim0; pairwise_disjoint i := i.elim0

/-- Singleton collection `{(x, y)}` inside `[a, b]`. -/
def single {a b : ℝ} (x y : ℝ) (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    NonoverlappingIntervals a b 1 where
  left _ := x; right _ := y; lower_le_left _ := hx; left_lt_right _ := hxy
  right_le_upper _ := hy; pairwise_disjoint i j hne := (hne (Subsingleton.elim i j)).elim

@[simp] theorem single_left {a b : ℝ} (x y : ℝ) (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b)
    (i : Fin 1) : (single x y hx hxy hy).left i = x := by rfl

@[simp] theorem single_right {a b : ℝ} (x y : ℝ) (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b)
    (i : Fin 1) : (single x y hx hxy hy).right i = y := by rfl

/-- Ordered two-interval collection `{(x₁, y₁), (x₂, y₂)}` inside `[a, b]`. -/
def two {a b : ℝ} (x₁ y₁ x₂ y₂ : ℝ) (hx₁ : a ≤ x₁) (h₁ : x₁ < y₁) (h₁₂ : y₁ ≤ x₂)
    (h₂ : x₂ < y₂) (hy₂ : y₂ ≤ b) : NonoverlappingIntervals a b 2 where
  left := ![x₁, x₂]; right := ![y₁, y₂]
  lower_le_left i := by fin_cases i <;> [exact hx₁; exact le_trans hx₁ (le_trans h₁.le h₁₂)]
  left_lt_right i := by fin_cases i <;> [exact h₁; exact h₂]
  right_le_upper i := by fin_cases i <;> [exact le_trans h₁₂ (le_trans h₂.le hy₂); exact hy₂]
  pairwise_disjoint i j hne := by
    dsimp only; rw [Set.disjoint_iff]; intro z ⟨hz₁, hz₂⟩
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith

@[simp] theorem two_left {a b : ℝ} (x₁ y₁ x₂ y₂ : ℝ) (hx₁ : a ≤ x₁) (h₁ : x₁ < y₁) (h₁₂ : y₁ ≤ x₂)
    (h₂ : x₂ < y₂) (hy₂ : y₂ ≤ b) (i : Fin 2) :
    (two x₁ y₁ x₂ y₂ hx₁ h₁ h₁₂ h₂ hy₂).left i = ![x₁, x₂] i := by rfl

@[simp] theorem two_right {a b : ℝ} (x₁ y₁ x₂ y₂ : ℝ) (hx₁ : a ≤ x₁) (h₁ : x₁ < y₁)
    (h₁₂ : y₁ ≤ x₂) (h₂ : x₂ < y₂) (hy₂ : y₂ ≤ b) (i : Fin 2) :
    (two x₁ y₁ x₂ y₂ hx₁ h₁ h₁₂ h₂ hy₂).right i = ![y₁, y₂] i := by rfl

/-- Interval collection built from nondecreasingly separated endpoint functions on `[a, b]`. -/
def ofOrdered {a b : ℝ} {m : ℕ} (left right : Fin m → ℝ) (ha : ∀ i, a ≤ left i)
    (hlt : ∀ i, left i < right i) (hb : ∀ i, right i ≤ b)
    (hord : ∀ i j : Fin m, i < j → right i ≤ left j) : NonoverlappingIntervals a b m where
  left := left; right := right; lower_le_left := ha; left_lt_right := hlt; right_le_upper := hb
  pairwise_disjoint i j hne := by
    dsimp only; rw [Set.disjoint_iff]; intro z ⟨hz₁, hz₂⟩
    rcases lt_or_gt_of_ne hne with hij | hji
    · linarith [hord i j hij, hz₁.2, hz₂.1]
    · linarith [hord j i hji, hz₁.1, hz₂.2]

@[simp] theorem ofOrdered_left {a b : ℝ} {m : ℕ} (left right : Fin m → ℝ)
    (ha : ∀ i, a ≤ left i) (hlt : ∀ i, left i < right i) (hb : ∀ i, right i ≤ b)
    (hord : ∀ i j : Fin m, i < j → right i ≤ left j) (i : Fin m) :
    (ofOrdered left right ha hlt hb hord).left i = left i := by rfl

@[simp] theorem ofOrdered_right {a b : ℝ} {m : ℕ} (left right : Fin m → ℝ)
    (ha : ∀ i, a ≤ left i) (hlt : ∀ i, left i < right i) (hb : ∀ i, right i ≤ b)
    (hord : ∀ i j : Fin m, i < j → right i ≤ left j) (i : Fin m) :
    (ofOrdered left right ha hlt hb hord).right i = right i := by rfl

/-- Interval collection built from adjacent chain inequalities `right i ≤ left (i + 1)`. -/
def ofChain {a b : ℝ} {m : ℕ} (left right : Fin m → ℝ) (ha : ∀ i, a ≤ left i)
    (hlt : ∀ i, left i < right i) (hb : ∀ i, right i ≤ b)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < m),
      right ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ left ⟨i + 1, hi⟩) : NonoverlappingIntervals a b m :=
  ofOrdered left right ha hlt hb (fun i j hij ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
    induction k generalizing i with
    | zero =>
      have hj : i.1 + 1 = j.1 := by omega
      simpa only [show (⟨i.1 + 1, hj ▸ j.2⟩ : Fin m) = j from Fin.ext hj] using
        hchain i.1 (hj ▸ j.2)
    | succ k ih =>
      have him : i.1 + 1 < m := by omega
      exact le_trans (hchain i.1 him) (le_trans (hlt ⟨i.1 + 1, him⟩).le
        (ih ⟨i.1 + 1, him⟩ (by change i.1 + 1 < j.1; omega) (by dsimp only; omega))))

@[simp] theorem ofChain_left {a b : ℝ} {m : ℕ} (left right : Fin m → ℝ) (ha : ∀ i, a ≤ left i)
    (hlt : ∀ i, left i < right i) (hb : ∀ i, right i ≤ b)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < m),
      right ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ left ⟨i + 1, hi⟩) (i : Fin m) :
    (ofChain left right ha hlt hb hchain).left i = left i := by rfl

@[simp] theorem ofChain_right {a b : ℝ} {m : ℕ} (left right : Fin m → ℝ) (ha : ∀ i, a ≤ left i)
    (hlt : ∀ i, left i < right i) (hb : ∀ i, right i ≤ b)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < m),
      right ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ left ⟨i + 1, hi⟩) (i : Fin m) :
    (ofChain left right ha hlt hb hchain).right i = right i := by rfl

/-- Interval collection built from `2 * m` strictly increasing points in `[a, b]`. -/
def ofStrictMono {a b : ℝ} {m : ℕ} (p : Fin (2 * m) → ℝ) (hp : StrictMono p)
    (hbounds : ∀ k, a ≤ p k ∧ p k ≤ b) : NonoverlappingIntervals a b m :=
  ofOrdered (fun i ↦ p ⟨2 * i.1, by omega⟩) (fun i ↦ p ⟨2 * i.1 + 1, by omega⟩)
    (fun i ↦ (hbounds _).1) (fun i ↦ hp (Fin.mk_lt_mk.mpr (by omega))) (fun i ↦ (hbounds _).2)
    (fun i j hij ↦ (hp (Fin.mk_lt_mk.mpr (by have : i.1 < j.1 := hij; omega))).le)

@[simp] theorem ofStrictMono_left {a b : ℝ} {m : ℕ} (p : Fin (2 * m) → ℝ) (hp : StrictMono p)
    (hbounds : ∀ k, a ≤ p k ∧ p k ≤ b) (i : Fin m) :
    (ofStrictMono p hp hbounds).left i = p ⟨2 * i.1, by omega⟩ := by rfl

@[simp] theorem ofStrictMono_right {a b : ℝ} {m : ℕ} (p : Fin (2 * m) → ℝ) (hp : StrictMono p)
    (hbounds : ∀ k, a ≤ p k ∧ p k ≤ b) (i : Fin m) :
    (ofStrictMono p hp hbounds).right i = p ⟨2 * i.1 + 1, by omega⟩ := by rfl

/-- Interval collection built from a chained list of endpoint pairs in `[a, b]`. -/
def ofPairList {a b : ℝ} (l : List (ℝ × ℝ))
    (hbounds : ∀ p ∈ l, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b)
    (hchain : l.IsChain (fun p q ↦ p.2 ≤ q.1)) : NonoverlappingIntervals a b l.length :=
  ofChain (fun i ↦ l[i].1) (fun i ↦ l[i].2)
    (fun i ↦ (hbounds l[i] (List.getElem_mem i.2)).1)
    (fun i ↦ (hbounds l[i] (List.getElem_mem i.2)).2.1)
    (fun i ↦ (hbounds l[i] (List.getElem_mem i.2)).2.2)
    (fun i hi ↦ (List.isChain_iff_getElem.mp hchain) i hi)

@[simp] theorem ofPairList_left {a b : ℝ} (l : List (ℝ × ℝ))
    (hbounds : ∀ p ∈ l, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b)
    (hchain : l.IsChain (fun p q ↦ p.2 ≤ q.1)) (i : Fin l.length) :
    (ofPairList l hbounds hchain).left i = l[i].1 := by rfl

@[simp] theorem ofPairList_right {a b : ℝ} (l : List (ℝ × ℝ))
    (hbounds : ∀ p ∈ l, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b)
    (hchain : l.IsChain (fun p q ↦ p.2 ≤ q.1)) (i : Fin l.length) :
    (ofPairList l hbounds hchain).right i = l[i].2 := by rfl

theorem sum_length_le {a b : ℝ} {m : ℕ} (E : NonoverlappingIntervals a b m)
    (s : Finset (Fin m)) {L R : ℝ} (hLR : L ≤ R) (hL : ∀ i ∈ s, L ≤ E.left i)
    (hR : ∀ i ∈ s, E.right i ≤ R) : ∑ i ∈ s, (E.right i - E.left i) ≤ R - L := by
  classical
  induction hs : s.card using Nat.strong_induction_on generalizing s L R with
  | ind k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne; · simpa using sub_nonneg.mpr hLR
    obtain ⟨i₀, hi₀, himax⟩ := s.exists_max_image E.right hne
    have hdisj : ∀ j ∈ s.erase i₀, E.right j ≤ E.left i₀ := fun j hj ↦ by
      obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj; by_contra hlt; rw [not_le] at hlt
      have hmid : max (E.left i₀) (E.left j) < E.right j := max_lt hlt (E.left_lt_right j)
      exact Set.disjoint_left.mp (E.pairwise_disjoint hj_ne.symm)
        (⟨by linarith [le_max_left (E.left i₀) (E.left j)], by linarith [himax j hj_mem]⟩ :
          (max (E.left i₀) (E.left j) + E.right j) / 2 ∈ Set.Ioo (E.left i₀) (E.right i₀))
        (⟨by linarith [le_max_right (E.left i₀) (E.left j)], by linarith⟩ :
          (max (E.left i₀) (E.left j) + E.right j) / 2 ∈ Set.Ioo (E.left j) (E.right j))
    have ih_b := ih (s.erase i₀).card (hs ▸ Finset.card_erase_lt_of_mem hi₀)
      (s.erase i₀) (hL i₀ hi₀) (fun j hj ↦ hL j (Finset.mem_of_mem_erase hj)) hdisj rfl
    rw [← Finset.add_sum_erase s _ hi₀]; linarith [hR i₀ hi₀]

theorem sum_length_le_sub {a b : ℝ} {m : ℕ} (E : NonoverlappingIntervals a b m) (hab : a ≤ b) :
    ∑ i : Fin m, (E.right i - E.left i) ≤ b - a :=
  E.sum_length_le Finset.univ hab (fun i _ ↦ E.lower_le_left i) (fun i _ ↦ E.right_le_upper i)

end NonoverlappingIntervals

/-- Finite collection of pairwise nonoverlapping open subintervals of `[0, 2π]`. -/
abbrev IntervalCollection := NonoverlappingIntervals 0 (2 * Real.pi)

theorem IntervalCollection.sum_length_le_two_pi {m : ℕ} (E : IntervalCollection m) :
    ∑ i : Fin m, (E.right i - E.left i) ≤ 2 * Real.pi := by
  simpa only [sub_zero] using E.sum_length_le_sub Real.two_pi_pos.le

/-! ### Extended $\Lambda$-variation functionals, 1D lifts, and predicates -/

/-- The `k`-shifted weight sequence `Λ_k(n) = Λ(k - 1 + n)` (for 1-based indexing `k ≥ 1`). -/
def shiftLambda (Λ : ℕ → ℝ) (k n : ℕ) : ℝ := Λ (k - 1 + n)

theorem shiftLambda_def (Λ : ℕ → ℝ) (k n : ℕ) : shiftLambda Λ k n = Λ (k - 1 + n) := by rfl

@[simp] theorem shiftLambda_one (Λ : ℕ → ℝ) : shiftLambda Λ 1 = Λ := by
  funext n; simp [shiftLambda_def]

theorem shiftLambda_apply_one (Λ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) : shiftLambda Λ k 1 = Λ k := by
  simp only [shiftLambda_def]; congr 1; omega

theorem shiftLambda_shiftLambda (Λ : ℕ → ℝ) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (n : ℕ) :
    shiftLambda (shiftLambda Λ k) j n = shiftLambda Λ (k - 1 + j) n := by
  simp only [shiftLambda_def]; congr 1; omega

/-- First partial $\Lambda$-variation $\Lambda V_1(f) \in [0, \infty]$. -/
def eLambdaVar₁ (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (m : ℕ) (E : IntervalCollection m), ∑ i : Fin m,
    ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) y| / ENNReal.ofReal (Λ (i.1 + 1))

/-- Second partial $\Lambda$-variation $\Lambda V_2(f) \in [0, \infty]$. -/
def eLambdaVar₂ (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (n : ℕ) (F : IntervalCollection n), ∑ j : Fin n,
    ENNReal.ofReal |intervalDiffY f x (F.left j) (F.right j)| / ENNReal.ofReal (Λ (j.1 + 1))

/-- Mixed $\Lambda$-variation $\Lambda V_{1,2}(f) \in [0, \infty]$. -/
def eLambdaVar₁₂ (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (n : ℕ) (E : IntervalCollection m) (F : IntervalCollection n),
    ∑ i : Fin m, ∑ j : Fin n,
      ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| /
        (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1)))

/-- Total $\Lambda$-variation `ΛV₁ + ΛV₂ + ΛV₁₂`. -/
def eLambdaVar (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  eLambdaVar₁ Λ f + eLambdaVar₂ Λ f + eLambdaVar₁₂ Λ f

/-- Partial $\Lambda$-variation $P\Lambda V(f) = \Lambda V_1(f) + \Lambda V_2(f)$. -/
def ePartialLambdaVar (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ := eLambdaVar₁ Λ f + eLambdaVar₂ Λ f

/-- Hardy variation functional on $[0, 2\pi]^2$. -/
def eHardyBV (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ (m : ℕ) (E : IntervalCollection m), ∑ i : Fin m,
    ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) 0|) +
  (⨆ (_ : ℝ) (n : ℕ) (F : IntervalCollection n), ∑ j : Fin n,
    ENNReal.ofReal |intervalDiffY f 0 (F.left j) (F.right j)|) +
  (⨆ (m : ℕ) (n : ℕ) (E : IntervalCollection m) (F : IntervalCollection n), ∑ i : Fin m,
    ∑ j : Fin n, ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|)

/-- One-dimensional $\Lambda$-variation of `g : ℝ → ℝ` on $[0, 2\pi]$. -/
def eLambdaVar1D (Λ : ℕ → ℝ) (g : ℝ → ℝ) : ℝ≥0∞ := ⨆ (m : ℕ) (E : IntervalCollection m),
  ∑ i : Fin m, ENNReal.ofReal |g (E.right i) - g (E.left i)| / ENNReal.ofReal (Λ (i.1 + 1))

theorem eLambdaVar₁_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : eLambdaVar₁ Λ f =
    ⨆ (y : ℝ) (m : ℕ) (E : IntervalCollection m), ∑ i : Fin m,
      ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) y| /
        ENNReal.ofReal (Λ (i.1 + 1)) := by rfl

theorem eLambdaVar₂_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : eLambdaVar₂ Λ f =
    ⨆ (x : ℝ) (n : ℕ) (F : IntervalCollection n), ∑ j : Fin n,
      ENNReal.ofReal |intervalDiffY f x (F.left j) (F.right j)| /
        ENNReal.ofReal (Λ (j.1 + 1)) := by rfl

theorem eLambdaVar₁₂_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : eLambdaVar₁₂ Λ f =
    ⨆ (m : ℕ) (n : ℕ) (E : IntervalCollection m) (F : IntervalCollection n), ∑ i : Fin m,
      ∑ j : Fin n, ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| /
        (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1))) := by rfl

theorem eLambdaVar_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar Λ f = eLambdaVar₁ Λ f + eLambdaVar₂ Λ f + eLambdaVar₁₂ Λ f := by rfl

theorem ePartialLambdaVar_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    ePartialLambdaVar Λ f = eLambdaVar₁ Λ f + eLambdaVar₂ Λ f := by rfl

theorem eHardyBV_def (f : ℝ → ℝ → ℝ) : eHardyBV f =
    (⨆ (m : ℕ) (E : IntervalCollection m), ∑ i : Fin m,
      ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) 0|) +
    (⨆ (_ : ℝ) (n : ℕ) (F : IntervalCollection n), ∑ j : Fin n,
      ENNReal.ofReal |intervalDiffY f 0 (F.left j) (F.right j)|) +
    (⨆ (m : ℕ) (n : ℕ) (E : IntervalCollection m) (F : IntervalCollection n), ∑ i : Fin m,
      ∑ j : Fin n, ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|) := by
  rfl

theorem eLambdaVar1D_def (Λ : ℕ → ℝ) (g : ℝ → ℝ) : eLambdaVar1D Λ g =
    ⨆ (m : ℕ) (E : IntervalCollection m), ∑ i : Fin m,
      ENNReal.ofReal |g (E.right i) - g (E.left i)| / ENNReal.ofReal (Λ (i.1 + 1)) := by rfl

/-- Bounded total $\Lambda$-variation `f ∈ ΛBV`. -/
def IsLambdaBV (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : Prop := eLambdaVar Λ f ≠ ⊤

/-- Bounded partial $\Lambda$-variation `f ∈ PΛBV`. -/
def IsPartialLambdaBV (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : Prop := ePartialLambdaVar Λ f ≠ ⊤

/-- Bounded variation in the sense of Hardy `f ∈ BV`. -/
def IsHardyBV (f : ℝ → ℝ → ℝ) : Prop := eHardyBV f ≠ ⊤

/-- Bounded partial variation `f ∈ PBV` (`λ_n ≡ 1`). -/
def IsPartialBV (f : ℝ → ℝ → ℝ) : Prop := IsPartialLambdaBV (fun _ ↦ 1) f

/-- Bounded harmonic variation `f ∈ HBV` (`λ_n = n`). -/
def IsHarmonicBV (f : ℝ → ℝ → ℝ) : Prop := IsLambdaBV (fun n ↦ (n : ℝ)) f

/-- Bounded partial harmonic variation `f ∈ PHBV` (`λ_n = n`). -/
def IsPartialHarmonicBV (f : ℝ → ℝ → ℝ) : Prop := IsPartialLambdaBV (fun n ↦ (n : ℝ)) f

/-- Continuity in $\Lambda$-variation `f ∈ CΛBV`: `lim_{k → ∞} Λ_k V(f) = 0`. -/
def IsContLambdaBV (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun k ↦ eLambdaVar (shiftLambda Λ k) f) Filter.atTop (𝓝 0)

/-- Admissibility condition on `Λ`: `1 < Λ 1`, `Λ` increasing on `k ≥ 1`, and `Λ k → ∞`. -/
def IsAdmissibleLambdaSeq (Λ : ℕ → ℝ) : Prop :=
  1 < Λ 1 ∧ (∀ k ≥ 1, Λ k ≤ Λ (k + 1)) ∧ Filter.Tendsto Λ Filter.atTop Filter.atTop

/-- One-dimensional bounded $\Lambda$-variation `g ∈ ΛBV(T)`. -/
def IsLambdaBV1D (Λ : ℕ → ℝ) (g : ℝ → ℝ) : Prop := eLambdaVar1D Λ g ≠ ⊤

/-- One-dimensional continuity in $\Lambda$-variation `g ∈ CΛBV(T)`. -/
def IsContLambdaBV1D (Λ : ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun k ↦ eLambdaVar1D (shiftLambda Λ k) g) Filter.atTop (𝓝 0)

theorem isLambdaBV_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : IsLambdaBV Λ f ↔ eLambdaVar Λ f ≠ ⊤ := Iff.rfl

theorem isPartialLambdaBV_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    IsPartialLambdaBV Λ f ↔ ePartialLambdaVar Λ f ≠ ⊤ := Iff.rfl

theorem isHardyBV_def (f : ℝ → ℝ → ℝ) : IsHardyBV f ↔ eHardyBV f ≠ ⊤ := Iff.rfl

theorem isPartialBV_def (f : ℝ → ℝ → ℝ) :
    IsPartialBV f ↔ IsPartialLambdaBV (fun _ ↦ 1) f := Iff.rfl

theorem isHarmonicBV_def (f : ℝ → ℝ → ℝ) :
    IsHarmonicBV f ↔ IsLambdaBV (fun n ↦ (n : ℝ)) f := Iff.rfl

theorem isPartialHarmonicBV_def (f : ℝ → ℝ → ℝ) :
    IsPartialHarmonicBV f ↔ IsPartialLambdaBV (fun n ↦ (n : ℝ)) f := Iff.rfl

theorem isContLambdaBV_def (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) : IsContLambdaBV Λ f ↔
    Filter.Tendsto (fun k ↦ eLambdaVar (shiftLambda Λ k) f) Filter.atTop (𝓝 0) := Iff.rfl

theorem isAdmissibleLambdaSeq_def (Λ : ℕ → ℝ) : IsAdmissibleLambdaSeq Λ ↔
    1 < Λ 1 ∧ (∀ k ≥ 1, Λ k ≤ Λ (k + 1)) ∧ Filter.Tendsto Λ Filter.atTop Filter.atTop := Iff.rfl

theorem isLambdaBV1D_def (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    IsLambdaBV1D Λ g ↔ eLambdaVar1D Λ g ≠ ⊤ := Iff.rfl

theorem isContLambdaBV1D_def (Λ : ℕ → ℝ) (g : ℝ → ℝ) : IsContLambdaBV1D Λ g ↔
    Filter.Tendsto (fun k ↦ eLambdaVar1D (shiftLambda Λ k) g) Filter.atTop (𝓝 0) := Iff.rfl

theorem IsLambdaBV.isPartialLambdaBV {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} (hf : IsLambdaBV Λ f) :
    IsPartialLambdaBV Λ f := ne_top_of_le_ne_top hf le_self_add

theorem IsPartialLambdaBV.eLambdaVar₁_ne_top {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsPartialLambdaBV Λ f) : eLambdaVar₁ Λ f ≠ ⊤ := ne_top_of_le_ne_top hf le_self_add

theorem IsPartialLambdaBV.eLambdaVar₂_ne_top {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsPartialLambdaBV Λ f) : eLambdaVar₂ Λ f ≠ ⊤ := ne_top_of_le_ne_top hf le_add_self

private lemma monotone_of_le_succ {Λ : ℕ → ℝ} (hmono : ∀ k ≥ 1, Λ k ≤ Λ (k + 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : Λ a ≤ Λ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ d ih => exact le_trans (ih (Nat.le_add_right a d)) (hmono _ (by omega))

theorem IsAdmissibleLambdaSeq.one_lt_one {Λ : ℕ → ℝ} (hΛ : IsAdmissibleLambdaSeq Λ) :
    1 < Λ 1 := hΛ.1

theorem IsAdmissibleLambdaSeq.mono {Λ : ℕ → ℝ} (hΛ : IsAdmissibleLambdaSeq Λ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : Λ a ≤ Λ b := monotone_of_le_succ hΛ.2.1 ha hab

theorem IsAdmissibleLambdaSeq.one_lt {Λ : ℕ → ℝ} (hΛ : IsAdmissibleLambdaSeq Λ)
    {k : ℕ} (hk : 1 ≤ k) : 1 < Λ k := lt_of_lt_of_le hΛ.1 (hΛ.mono le_rfl hk)

theorem IsAdmissibleLambdaSeq.pos {Λ : ℕ → ℝ} (hΛ : IsAdmissibleLambdaSeq Λ)
    {k : ℕ} (hk : 1 ≤ k) : 0 < Λ k := lt_trans zero_lt_one (hΛ.one_lt hk)

theorem IsAdmissibleLambdaSeq.shiftLambda {Λ : ℕ → ℝ} (hΛ : IsAdmissibleLambdaSeq Λ)
    {k : ℕ} (hk : 1 ≤ k) : IsAdmissibleLambdaSeq (shiftLambda Λ k) := by
  refine ⟨by rw [shiftLambda_apply_one Λ hk]; exact hΛ.one_lt hk, fun n _ ↦ ?_,
    Filter.tendsto_atTop.mpr fun b ↦ ?_⟩
  · simpa only [shiftLambda_def, show k - 1 + (n + 1) = k - 1 + n + 1 by omega] using
      hΛ.2.1 (k - 1 + n) (by omega)
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hΛ.2.2 b)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN (k - 1 + n) (by omega)⟩

/-! ### Sum bounds and 1D lifts -/

theorem sum_intervalDiffX_le_eLambdaVar₁ {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} (y : ℝ)
    {m : ℕ} (E : IntervalCollection m) : ∑ i : Fin m,
      ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) y| / ENNReal.ofReal (Λ (i.1 + 1)) ≤
      eLambdaVar₁ Λ f := le_iSup₂_of_le y m (le_iSup_of_le E le_rfl)

theorem sum_intervalDiffY_le_eLambdaVar₂ {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} (x : ℝ)
    {n : ℕ} (F : IntervalCollection n) : ∑ j : Fin n,
      ENNReal.ofReal |intervalDiffY f x (F.left j) (F.right j)| / ENNReal.ofReal (Λ (j.1 + 1)) ≤
      eLambdaVar₂ Λ f := le_iSup₂_of_le x n (le_iSup_of_le F le_rfl)

theorem sum_rectDiff_le_eLambdaVar₁₂ {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    {m n : ℕ} (E : IntervalCollection m) (F : IntervalCollection n) :
    ∑ i : Fin m, ∑ j : Fin n,
      ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| /
        (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1))) ≤ eLambdaVar₁₂ Λ f :=
  le_iSup₂_of_le m n (le_iSup₂_of_le E F le_rfl)

theorem sum_le_eLambdaVar1D {Λ : ℕ → ℝ} {g : ℝ → ℝ} {m : ℕ} (E : IntervalCollection m) :
    ∑ i : Fin m, ENNReal.ofReal |g (E.right i) - g (E.left i)| / ENNReal.ofReal (Λ (i.1 + 1)) ≤
      eLambdaVar1D Λ g := le_iSup₂_of_le m E le_rfl

theorem eLambdaVar₁_le_iff {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {c : ℝ≥0∞} :
    eLambdaVar₁ Λ f ≤ c ↔ ∀ (y : ℝ) (m : ℕ) (E : IntervalCollection m),
      ∑ i : Fin m, ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) y| /
        ENNReal.ofReal (Λ (i.1 + 1)) ≤ c := by simp only [eLambdaVar₁_def, iSup_le_iff]

theorem eLambdaVar₂_le_iff {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {c : ℝ≥0∞} :
    eLambdaVar₂ Λ f ≤ c ↔ ∀ (x : ℝ) (n : ℕ) (F : IntervalCollection n),
      ∑ j : Fin n, ENNReal.ofReal |intervalDiffY f x (F.left j) (F.right j)| /
        ENNReal.ofReal (Λ (j.1 + 1)) ≤ c := by simp only [eLambdaVar₂_def, iSup_le_iff]

theorem eLambdaVar₁₂_le_iff {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {c : ℝ≥0∞} :
    eLambdaVar₁₂ Λ f ≤ c ↔ ∀ (m n : ℕ) (E : IntervalCollection m) (F : IntervalCollection n),
      ∑ i : Fin m, ∑ j : Fin n,
        ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| /
          (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1))) ≤ c := by
  simp only [eLambdaVar₁₂_def, iSup_le_iff]

theorem eLambdaVar1D_le_iff {Λ : ℕ → ℝ} {g : ℝ → ℝ} {c : ℝ≥0∞} :
    eLambdaVar1D Λ g ≤ c ↔ ∀ (m : ℕ) (E : IntervalCollection m), ∑ i : Fin m,
      ENNReal.ofReal |g (E.right i) - g (E.left i)| / ENNReal.ofReal (Λ (i.1 + 1)) ≤ c := by
  simp only [eLambdaVar1D_def, iSup_le_iff]

@[simp] theorem eLambdaVar₁_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar₁ Λ (fun x _ ↦ g x) = eLambdaVar1D Λ g := by
  simp only [eLambdaVar₁_def, intervalDiffX_def, eLambdaVar1D_def, iSup_const]

@[simp] theorem eLambdaVar₂_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar₂ Λ (fun x _ ↦ g x) = 0 := by simp [eLambdaVar₂_def, intervalDiffY_def]

@[simp] theorem eLambdaVar₁₂_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar₁₂ Λ (fun x _ ↦ g x) = 0 := by simp [eLambdaVar₁₂_def, rectDiff_def]

@[simp] theorem eLambdaVar_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar Λ (fun x _ ↦ g x) = eLambdaVar1D Λ g := by simp [eLambdaVar_def]

@[simp] theorem ePartialLambdaVar_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    ePartialLambdaVar Λ (fun x _ ↦ g x) = eLambdaVar1D Λ g := by simp [ePartialLambdaVar_def]

@[simp] theorem isLambdaBV_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    IsLambdaBV Λ (fun x _ ↦ g x) ↔ IsLambdaBV1D Λ g := by simp [isLambdaBV_def, isLambdaBV1D_def]

@[simp] theorem isPartialLambdaBV_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    IsPartialLambdaBV Λ (fun x _ ↦ g x) ↔ IsLambdaBV1D Λ g := by
  simp [isPartialLambdaBV_def, isLambdaBV1D_def]

@[simp] theorem isContLambdaBV_const_snd (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    IsContLambdaBV Λ (fun x _ ↦ g x) ↔ IsContLambdaBV1D Λ g := by
  simp [isContLambdaBV_def, isContLambdaBV1D_def]

@[simp] theorem eLambdaVar₁_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar₁ Λ (fun _ y ↦ g y) = 0 := by simp [eLambdaVar₁_def, intervalDiffX_def]

@[simp] theorem eLambdaVar₂_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar₂ Λ (fun _ y ↦ g y) = eLambdaVar1D Λ g := by
  simp only [eLambdaVar₂_def, intervalDiffY_def, eLambdaVar1D_def, iSup_const]

@[simp] theorem eLambdaVar₁₂_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar₁₂ Λ (fun _ y ↦ g y) = 0 := by simp [eLambdaVar₁₂_def, rectDiff_def]

@[simp] theorem eLambdaVar_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    eLambdaVar Λ (fun _ y ↦ g y) = eLambdaVar1D Λ g := by simp [eLambdaVar_def]

@[simp] theorem ePartialLambdaVar_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    ePartialLambdaVar Λ (fun _ y ↦ g y) = eLambdaVar1D Λ g := by simp [ePartialLambdaVar_def]

@[simp] theorem isLambdaBV_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    IsLambdaBV Λ (fun _ y ↦ g y) ↔ IsLambdaBV1D Λ g := by simp [isLambdaBV_def, isLambdaBV1D_def]

@[simp] theorem isPartialLambdaBV_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    IsPartialLambdaBV Λ (fun _ y ↦ g y) ↔ IsLambdaBV1D Λ g := by
  simp [isPartialLambdaBV_def, isLambdaBV1D_def]

@[simp] theorem isContLambdaBV_const_fst (Λ : ℕ → ℝ) (g : ℝ → ℝ) :
    IsContLambdaBV Λ (fun _ y ↦ g y) ↔ IsContLambdaBV1D Λ g := by
  simp [isContLambdaBV_def, isContLambdaBV1D_def]

/-! ### Core theorems: Hardy embedding, equivalences, bounds, monotonicity, scaling,
  subadditivity -/

private lemma exists_shift_mem_Ico (x : ℝ) :
    ∃ (k : ℤ) (x₀ : ℝ), 0 ≤ x₀ ∧ x₀ < 2 * Real.pi ∧ x = x₀ + (k : ℝ) * (2 * Real.pi) :=
  ⟨⌊x / (2 * Real.pi)⌋, x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi),
    by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))],
    by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))],
    by ring⟩

private lemma eLambdaVar₁_one_le_slice_add_rect {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f) :
    eLambdaVar₁ (fun _ ↦ 1) f ≤
      (⨆ (m : ℕ) (E : IntervalCollection m), ∑ i : Fin m,
        ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) 0|) +
      (⨆ (m : ℕ) (n : ℕ) (E : IntervalCollection m) (F : IntervalCollection n), ∑ i : Fin m,
        ∑ j : Fin n, ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|)
          := by
  rw [eLambdaVar₁_le_iff]; intro y m E
  obtain ⟨_, y₀, hy₀_0, hy₀_2pi, hy_eq⟩ := exists_shift_mem_Ico y
  simp only [ENNReal.ofReal_one, div_one, show ∀ i, intervalDiffX f (E.left i) (E.right i) y =
    intervalDiffX f (E.left i) (E.right i) y₀ from fun i ↦ by
    simp only [intervalDiffX_def, hy_eq, hf.add_int_mul_two_pi_right]]
  rcases eq_or_lt_of_le hy₀_0 with rfl | hy₀_pos
  · exact le_trans (le_iSup₂_of_le m E le_rfl) le_self_add
  · let F₀ := NonoverlappingIntervals.single 0 y₀ le_rfl hy₀_pos hy₀_2pi.le
    have hsplit : ∑ i : Fin m, ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) y₀| ≤
        (∑ i : Fin m, ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) 0|) +
        ∑ i : Fin m, ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F₀.left 0)
          (F₀.right 0)| := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show intervalDiffX f (E.left i) (E.right i) y₀ =
          intervalDiffX f (E.left i) (E.right i) 0 +
            rectDiff f (E.left i) (E.right i) (F₀.left 0) (F₀.right 0) by
        simp only [intervalDiffX_def, rectDiff_def, F₀, NonoverlappingIntervals.single_left,
          NonoverlappingIntervals.single_right]; ring]
      exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le
    refine hsplit.trans (add_le_add (le_iSup₂_of_le m E le_rfl) ?_)
    have hT₃ := le_iSup₂_of_le (f := fun (E : IntervalCollection m) (F : IntervalCollection 1) ↦
      ∑ i : Fin m, ∑ j : Fin 1,
        ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|) E F₀ le_rfl
    have hT₃' := le_trans hT₃ (le_iSup₂ (f := fun m n ↦
      ⨆ (E : IntervalCollection m), ⨆ (F : IntervalCollection n), ∑ i, ∑ j,
        ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|) m 1)
    simpa only [Fin.sum_univ_one] using hT₃'

/-- Hardy variation controls partial variation with constant `2` for $2\pi$-biperiodic maps. -/
theorem ePartialLambdaVar_one_le_two_mul_eHardyBV {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f) :
    ePartialLambdaVar (fun _ ↦ 1) f ≤ 2 * eHardyBV f := by
  let T₁ := ⨆ (m : ℕ) (E : IntervalCollection m),
    ∑ i : Fin m, ENNReal.ofReal |intervalDiffX f (E.left i) (E.right i) 0|
  let T₂ := ⨆ (_ : ℝ) (n : ℕ) (F : IntervalCollection n),
    ∑ j : Fin n, ENNReal.ofReal |intervalDiffY f 0 (F.left j) (F.right j)|
  let T₃ := ⨆ (m : ℕ) (n : ℕ) (E : IntervalCollection m) (F : IntervalCollection n), ∑ i : Fin m,
    ∑ j : Fin n, ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|
  have h1 : eLambdaVar₁ (fun _ ↦ 1) f ≤ T₁ + T₃ := eLambdaVar₁_one_le_slice_add_rect hf
  have h2 : eLambdaVar₂ (fun _ ↦ 1) f ≤ T₂ + T₃ := by
    have hf_flip : IsBiPeriodic2Pi (fun u v ↦ f v u) :=
      ⟨fun u v ↦ hf.2 v u, fun u v ↦ hf.1 v u⟩
    have hflip := eLambdaVar₁_one_le_slice_add_rect hf_flip
    refine hflip.trans (add_le_add ?_ ?_)
    · exact iSup₂_le fun n F ↦ le_trans (le_iSup₂_of_le n F le_rfl) (le_iSup (fun _ : ℝ ↦ ⨆ n,
        ⨆ (F : IntervalCollection n), ∑ j,
          ENNReal.ofReal |intervalDiffY f 0 (F.left j) (F.right j)|) (0 : ℝ))
    · refine iSup₂_le fun n m ↦ iSup₂_le fun F E ↦ ?_
      rw [Finset.sum_comm]
      have hsub : ∑ i : Fin m, ∑ j : Fin n,
          ENNReal.ofReal |rectDiff (fun u v ↦ f v u) (F.left j) (F.right j) (E.left i)
            (E.right i)| = ∑ i : Fin m, ∑ j : Fin n,
          ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          congr 2; simp only [rectDiff_def]; ring
      exact hsub ▸ le_trans (le_iSup₂_of_le E F le_rfl) (le_iSup₂ (f := fun m n ↦
        ⨆ (E : IntervalCollection m), ⨆ (F : IntervalCollection n), ∑ i, ∑ j,
          ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|) m n)
  rw [ePartialLambdaVar_def, two_mul, eHardyBV_def]
  exact (add_le_add h1 h2).trans
    (add_le_add (add_le_add le_self_add le_rfl) (add_le_add le_add_self le_rfl))

theorem IsHardyBV.isPartialBV {f : ℝ → ℝ → ℝ} (hBV : IsHardyBV f) (hf : IsBiPeriodic2Pi f) :
    IsPartialBV f := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hBV)
    (ePartialLambdaVar_one_le_two_mul_eHardyBV hf)

theorem IsHardyBV.isLambdaBV_one {f : ℝ → ℝ → ℝ} (hBV : IsHardyBV f) (hf : IsBiPeriodic2Pi f) :
    IsLambdaBV (fun _ ↦ 1) f := by
  have h12 : eLambdaVar₁₂ (fun _ ↦ 1) f ≤ eHardyBV f := by
    rw [eLambdaVar₁₂_le_iff]; intro m n E F; simp only [ENNReal.ofReal_one, mul_one, div_one]
    exact le_trans (le_trans (le_iSup₂_of_le E F le_rfl) (le_iSup₂ (f := fun m n ↦
      ⨆ (E : IntervalCollection m), ⨆ (F : IntervalCollection n), ∑ i, ∑ j,
        ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)|) m n))
      le_add_self
  rw [isLambdaBV_def, eLambdaVar_def, ← ePartialLambdaVar_def]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hBV, hBV⟩)
    (add_le_add (ePartialLambdaVar_one_le_two_mul_eHardyBV hf) h12)

/-- For $2\pi$-biperiodic functions, unit-weight $\Lambda BV$ coincides with Hardy $BV$. -/
theorem isLambdaBV_one_iff_isHardyBV {f : ℝ → ℝ → ℝ} (hf : IsBiPeriodic2Pi f) :
    IsLambdaBV (fun _ ↦ 1) f ↔ IsHardyBV f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isLambdaBV_one hf⟩
  have hle : eHardyBV f ≤ eLambdaVar (fun _ ↦ 1) f := by
    rw [eHardyBV_def, eLambdaVar_def]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact iSup₂_le fun m E ↦ by simpa only [ENNReal.ofReal_one, div_one] using
        sum_intervalDiffX_le_eLambdaVar₁ (Λ := fun _ ↦ 1) (f := f) 0 E
    · exact iSup_le fun _ ↦ iSup₂_le fun n F ↦ by
        have hs := sum_intervalDiffY_le_eLambdaVar₂ (Λ := fun _ ↦ 1) (f := f) 0 F
        simpa only [ENNReal.ofReal_one, div_one] using hs
    · exact iSup₂_le fun m n ↦ iSup₂_le fun E F ↦ by
        have hs := sum_rectDiff_le_eLambdaVar₁₂ (Λ := fun _ ↦ 1) (f := f) E F
        simpa only [ENNReal.ofReal_one, mul_one, div_one] using hs
  exact ne_top_of_le_ne_top h hle

private lemma abs_single_le_1D {Λ : ℕ → ℝ} {g : ℝ → ℝ} (hvar : eLambdaVar1D Λ g ≠ ⊤)
    (hΛ1 : 0 < Λ 1) {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) : |g b - g a| ≤ Λ 1 * (eLambdaVar1D Λ g).toReal := by
  have hs : ∀ {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 2 * Real.pi),
      |g v - g u| ≤ Λ 1 * (eLambdaVar1D Λ g).toReal := fun {u v} hu huv hv ↦ by
    have hsum := sum_le_eLambdaVar1D (Λ := Λ) (g := g)
      (NonoverlappingIntervals.single u v hu huv hv)
    rw [Fin.sum_univ_one, Fin.val_zero, zero_add, NonoverlappingIntervals.single_left,
      NonoverlappingIntervals.single_right, ← ENNReal.ofReal_div_of_pos hΛ1] at hsum
    rw [mul_comm]
    exact (div_le_iff₀ hΛ1).mp (by
      simpa only [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hΛ1.le)] using
        ENNReal.toReal_mono hvar hsum)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hs ha.1 hab hb.2
  · simp only [sub_self, abs_zero]; positivity
  · simpa only [abs_sub_comm] using hs hb.1 hba ha.2

theorem abs_intervalDiffX_le_of_mem_Icc {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hvar : eLambdaVar₁ Λ f ≠ ⊤) (hΛ1 : 0 < Λ 1) {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) (y : ℝ) :
    |intervalDiffX f a b y| ≤ Λ 1 * (eLambdaVar₁ Λ f).toReal := by
  have hle : eLambdaVar1D Λ (fun t ↦ f t y) ≤ eLambdaVar₁ Λ f := by
    rw [eLambdaVar1D_le_iff]; intro p E
    simpa only [intervalDiffX_def] using sum_intervalDiffX_le_eLambdaVar₁ (Λ := Λ) (f := f) y E
  exact le_trans (abs_single_le_1D (ne_top_of_le_ne_top hvar hle) hΛ1 ha hb)
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hvar hle) hΛ1.le)

theorem abs_intervalDiffY_le_of_mem_Icc {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hvar : eLambdaVar₂ Λ f ≠ ⊤) (hΛ1 : 0 < Λ 1) {c d : ℝ} (hc : c ∈ Set.Icc 0 (2 * Real.pi))
    (hd : d ∈ Set.Icc 0 (2 * Real.pi)) (x : ℝ) :
    |intervalDiffY f x c d| ≤ Λ 1 * (eLambdaVar₂ Λ f).toReal :=
  abs_intervalDiffX_le_of_mem_Icc (f := fun u v ↦ f v u) hvar hΛ1 hc hd x

/-- Global oscillation bound on $\mathbb{R}^2$ for $2\pi$-biperiodic functions in $P\Lambda BV$. -/
theorem IsPartialLambdaBV.abs_sub_le {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf_bv : IsPartialLambdaBV Λ f) (hf_per : IsBiPeriodic2Pi f) (hΛ1 : 0 < Λ 1)
    (x₁ y₁ x₂ y₂ : ℝ) : |f x₁ y₁ - f x₂ y₂| ≤ Λ 1 * (ePartialLambdaVar Λ f).toReal := by
  obtain ⟨_, x₁', hx₁_0, hx₁_2pi, hx₁_eq⟩ := exists_shift_mem_Ico x₁
  obtain ⟨_, y₁', hy₁_0, hy₁_2pi, hy₁_eq⟩ := exists_shift_mem_Ico y₁
  obtain ⟨_, x₂', hx₂_0, hx₂_2pi, hx₂_eq⟩ := exists_shift_mem_Ico x₂
  obtain ⟨_, y₂', hy₂_0, hy₂_2pi, hy₂_eq⟩ := exists_shift_mem_Ico y₂
  have htri : |f x₁' y₁' - f x₂' y₂'| ≤ |intervalDiffX f x₂' x₁' y₁'| +
      |intervalDiffY f x₂' y₂' y₁'| := by
    rw [show f x₁' y₁' - f x₂' y₂' = intervalDiffX f x₂' x₁' y₁' +
      intervalDiffY f x₂' y₂' y₁' by simp only [intervalDiffX_def, intervalDiffY_def]; ring]
    exact abs_add_le _ _
  have hb₁ := abs_intervalDiffX_le_of_mem_Icc hf_bv.eLambdaVar₁_ne_top hΛ1
    ⟨hx₂_0, hx₂_2pi.le⟩ ⟨hx₁_0, hx₁_2pi.le⟩ y₁'
  have hb₂ := abs_intervalDiffY_le_of_mem_Icc hf_bv.eLambdaVar₂_ne_top hΛ1
    ⟨hy₂_0, hy₂_2pi.le⟩ ⟨hy₁_0, hy₁_2pi.le⟩ x₂'
  rw [show f x₁ y₁ = f x₁' y₁' by rw [hx₁_eq, hy₁_eq, hf_per.add_int_mul_two_pi],
    show f x₂ y₂ = f x₂' y₂' by rw [hx₂_eq, hy₂_eq, hf_per.add_int_mul_two_pi],
    ePartialLambdaVar_def, ENNReal.toReal_add hf_bv.eLambdaVar₁_ne_top
    hf_bv.eLambdaVar₂_ne_top, mul_add]; linarith

/-- Uniform boundedness on $\mathbb{R}^2$ for $2\pi$-biperiodic functions in $P\Lambda BV$. -/
theorem IsPartialLambdaBV.abs_le {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf_bv : IsPartialLambdaBV Λ f) (hf_per : IsBiPeriodic2Pi f) (hΛ1 : 0 < Λ 1)
    (x y : ℝ) : |f x y| ≤ |f 0 0| + Λ 1 * (ePartialLambdaVar Λ f).toReal := by
  have htri : |f x y| ≤ |f 0 0| + |f x y - f 0 0| := by
    conv_lhs => rw [show f x y = f 0 0 + (f x y - f 0 0) by ring]
    exact abs_add_le _ _
  linarith [hf_bv.abs_sub_le hf_per hΛ1 x y 0 0]

theorem eLambdaVar₁_le_of_le {Λ₁ Λ₂ : ℕ → ℝ} (hΛ : ∀ k ≥ 1, Λ₁ k ≤ Λ₂ k) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁ Λ₂ f ≤ eLambdaVar₁ Λ₁ f := by
  rw [eLambdaVar₁_le_iff]; intro y m E; exact le_trans (Finset.sum_le_sum fun i _ ↦
    ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (hΛ _ (Nat.succ_pos _))) _)
    (sum_intervalDiffX_le_eLambdaVar₁ y E)

theorem eLambdaVar₂_le_of_le {Λ₁ Λ₂ : ℕ → ℝ} (hΛ : ∀ k ≥ 1, Λ₁ k ≤ Λ₂ k) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₂ Λ₂ f ≤ eLambdaVar₂ Λ₁ f := eLambdaVar₁_le_of_le hΛ (fun u v ↦ f v u)

theorem eLambdaVar₁₂_le_of_le {Λ₁ Λ₂ : ℕ → ℝ} (hΛ : ∀ k ≥ 1, Λ₁ k ≤ Λ₂ k) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁₂ Λ₂ f ≤ eLambdaVar₁₂ Λ₁ f := by
  rw [eLambdaVar₁₂_le_iff]; intro m n E F
  exact le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ENNReal.div_le_div_left
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (hΛ _ (Nat.succ_pos _)))
      (ENNReal.ofReal_le_ofReal (hΛ _ (Nat.succ_pos _)))) _) (sum_rectDiff_le_eLambdaVar₁₂ E F)

theorem ePartialLambdaVar_le_of_le {Λ₁ Λ₂ : ℕ → ℝ} (hΛ : ∀ k ≥ 1, Λ₁ k ≤ Λ₂ k)
    (f : ℝ → ℝ → ℝ) : ePartialLambdaVar Λ₂ f ≤ ePartialLambdaVar Λ₁ f :=
  add_le_add (eLambdaVar₁_le_of_le hΛ f) (eLambdaVar₂_le_of_le hΛ f)

theorem eLambdaVar_le_of_le {Λ₁ Λ₂ : ℕ → ℝ} (hΛ : ∀ k ≥ 1, Λ₁ k ≤ Λ₂ k) (f : ℝ → ℝ → ℝ) :
    eLambdaVar Λ₂ f ≤ eLambdaVar Λ₁ f :=
  add_le_add (ePartialLambdaVar_le_of_le hΛ f) (eLambdaVar₁₂_le_of_le hΛ f)

theorem IsPartialLambdaBV.mono_seq {Λ₁ Λ₂ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsPartialLambdaBV Λ₁ f) (hΛ : ∀ k ≥ 1, Λ₁ k ≤ Λ₂ k) : IsPartialLambdaBV Λ₂ f :=
  ne_top_of_le_ne_top hf (ePartialLambdaVar_le_of_le hΛ f)

theorem IsLambdaBV.mono_seq {Λ₁ Λ₂ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsLambdaBV Λ₁ f) (hΛ : ∀ k ≥ 1, Λ₁ k ≤ Λ₂ k) : IsLambdaBV Λ₂ f :=
  ne_top_of_le_ne_top hf (eLambdaVar_le_of_le hΛ f)

private lemma div_ofReal_const_mul (a c d : ℝ) (hc : 0 < c) :
    ENNReal.ofReal a / ENNReal.ofReal (c * d) =
      (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal a / ENNReal.ofReal d) := by
  rw [ENNReal.ofReal_mul hc.le, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top)]; ring

theorem eLambdaVar₁_const_mul {c : ℝ} (hc : 0 < c) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁ (fun k ↦ c * Λ k) f = (ENNReal.ofReal c)⁻¹ * eLambdaVar₁ Λ f := by
  simp only [eLambdaVar₁_def, div_ofReal_const_mul _ _ _ hc, ← Finset.mul_sum, ← ENNReal.mul_iSup]

theorem eLambdaVar₂_const_mul {c : ℝ} (hc : 0 < c) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₂ (fun k ↦ c * Λ k) f = (ENNReal.ofReal c)⁻¹ * eLambdaVar₂ Λ f :=
  eLambdaVar₁_const_mul hc Λ (fun u v ↦ f v u)

theorem ePartialLambdaVar_const_mul {c : ℝ} (hc : 0 < c) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    ePartialLambdaVar (fun k ↦ c * Λ k) f = (ENNReal.ofReal c)⁻¹ * ePartialLambdaVar Λ f := by
  simp only [ePartialLambdaVar_def, eLambdaVar₁_const_mul hc, eLambdaVar₂_const_mul hc, mul_add]

theorem eLambdaVar₁₂_const_mul {c : ℝ} (hc : 0 < c) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁₂ (fun k ↦ c * Λ k) f =
      (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c)⁻¹ * eLambdaVar₁₂ Λ f := by
  have hterm : ∀ a d₁ d₂ : ℝ,
      ENNReal.ofReal a / (ENNReal.ofReal (c * d₁) * ENNReal.ofReal (c * d₂)) =
        (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c)⁻¹ *
          (ENNReal.ofReal a / (ENNReal.ofReal d₁ * ENNReal.ofReal d₂)) := fun a d₁ d₂ ↦ by
    have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul hc.le,
      show ENNReal.ofReal c * ENNReal.ofReal d₁ * (ENNReal.ofReal c * ENNReal.ofReal d₂) =
        (ENNReal.ofReal c * ENNReal.ofReal c) * (ENNReal.ofReal d₁ * ENNReal.ofReal d₂) by ring,
      div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (mul_ne_zero h0 h0)) (Or.inl
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)),
      ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]; ring
  simp only [eLambdaVar₁₂_def, hterm, ← Finset.mul_sum, ← ENNReal.mul_iSup]

/-- For positive two-sided bounded weights `c ≤ Λ k ≤ C`, $P\Lambda BV$ coincides with $PBV$. -/
theorem isPartialLambdaBV_iff_isPartialBV_of_bounds {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    {c C : ℝ} (hc : 0 < c) (hlow : ∀ k ≥ 1, c ≤ Λ k) (hhigh : ∀ k ≥ 1, Λ k ≤ C) :
    IsPartialLambdaBV Λ f ↔ IsPartialBV f := by
  have hC : 0 < C := hc.trans_le ((hlow 1 le_rfl).trans (hhigh 1 le_rfl))
  have hconst : ∀ {r : ℝ}, 0 < r → (IsPartialLambdaBV (fun _ ↦ r) f ↔ IsPartialBV f) :=
    fun {r} hr ↦ by
      rw [isPartialLambdaBV_def, isPartialBV_def, isPartialLambdaBV_def,
        show (fun _ : ℕ ↦ r) = fun _ ↦ r * (1 : ℝ) from funext fun _ ↦ (mul_one r).symm,
        ePartialLambdaVar_const_mul hr]
      have h0 : (ENNReal.ofReal r)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have ht : (ENNReal.ofReal r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'
      simp [ENNReal.mul_eq_top, h0, ht]
  exact ⟨fun h ↦ (hconst hC).mp (h.mono_seq hhigh), fun h ↦ ((hconst hc).mpr h).mono_seq hlow⟩

/-- For positive two-sided bounded weights and $2\pi$-biperiodic functions, $\Lambda BV = BV$. -/
theorem isLambdaBV_iff_isHardyBV_of_bounds {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsBiPeriodic2Pi f) {c C : ℝ} (hc : 0 < c)
    (hlow : ∀ k ≥ 1, c ≤ Λ k) (hhigh : ∀ k ≥ 1, Λ k ≤ C) :
    IsLambdaBV Λ f ↔ IsHardyBV f := by
  have hC : 0 < C := hc.trans_le ((hlow 1 le_rfl).trans (hhigh 1 le_rfl))
  have hconst : ∀ {r : ℝ}, 0 < r →
      (IsLambdaBV (fun _ ↦ r) f ↔ IsLambdaBV (fun _ ↦ 1) f) := fun {r} hr ↦ by
    have h0 : (ENNReal.ofReal r)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    have ht : (ENNReal.ofReal r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'
    rw [isLambdaBV_def, isLambdaBV_def, eLambdaVar_def, eLambdaVar_def, ← ePartialLambdaVar_def,
      ← ePartialLambdaVar_def, show (fun _ : ℕ ↦ r) = fun _ ↦ r * (1 : ℝ) from
      funext fun _ ↦ (mul_one r).symm, ePartialLambdaVar_const_mul hr, eLambdaVar₁₂_const_mul hr]
    simp [ENNReal.mul_eq_top, h0, ht]
  exact ⟨fun h ↦ (isLambdaBV_one_iff_isHardyBV hf).mp ((hconst hC).mp (h.mono_seq hhigh)),
    fun h ↦ ((hconst hc).mpr ((isLambdaBV_one_iff_isHardyBV hf).mpr h)).mono_seq hlow⟩

@[simp] theorem eLambdaVar₁_zero (Λ : ℕ → ℝ) : eLambdaVar₁ Λ 0 = 0 := by
  simp [eLambdaVar₁_def, intervalDiffX_def]

@[simp] theorem eLambdaVar₂_zero (Λ : ℕ → ℝ) : eLambdaVar₂ Λ 0 = 0 := by
  simp [eLambdaVar₂_def, intervalDiffY_def]

@[simp] theorem eLambdaVar₁₂_zero (Λ : ℕ → ℝ) : eLambdaVar₁₂ Λ 0 = 0 := by
  simp [eLambdaVar₁₂_def, rectDiff_def]

@[simp] theorem eLambdaVar_zero (Λ : ℕ → ℝ) : eLambdaVar Λ 0 = 0 := by simp [eLambdaVar_def]

@[simp] theorem ePartialLambdaVar_zero (Λ : ℕ → ℝ) : ePartialLambdaVar Λ 0 = 0 := by
  simp [ePartialLambdaVar_def]

@[simp] theorem eLambdaVar₁_neg (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁ Λ (-f) = eLambdaVar₁ Λ f := by
  simp only [eLambdaVar₁_def, intervalDiffX_def, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

@[simp] theorem eLambdaVar₂_neg (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₂ Λ (-f) = eLambdaVar₂ Λ f := eLambdaVar₁_neg Λ (fun u v ↦ f v u)

@[simp] theorem eLambdaVar₁₂_neg (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁₂ Λ (-f) = eLambdaVar₁₂ Λ f := by
  have h : ∀ a b c d : ℝ, |rectDiff (-f) a b c d| = |rectDiff f a b c d| := fun a b c d ↦ by
    simp only [rectDiff_def, Pi.neg_apply]
    rw [show -f a c - -f a d - -f b c + -f b d = -(f a c - f a d - f b c + f b d) by ring,
      abs_neg]
  simp only [eLambdaVar₁₂_def, h]

@[simp] theorem eLambdaVar_neg (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar Λ (-f) = eLambdaVar Λ f := by simp [eLambdaVar_def]

@[simp] theorem ePartialLambdaVar_neg (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    ePartialLambdaVar Λ (-f) = ePartialLambdaVar Λ f := by simp [ePartialLambdaVar_def]

private lemma ofReal_abs_mul_div (c x : ℝ) (d : ℝ≥0∞) :
    ENNReal.ofReal |c * x| / d = ENNReal.ofReal |c| * (ENNReal.ofReal |x| / d) := by
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c), mul_div_assoc]

@[simp] theorem eLambdaVar₁_smul (c : ℝ) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁ Λ (fun x y ↦ c * f x y) = ENNReal.ofReal |c| * eLambdaVar₁ Λ f := by
  simp only [eLambdaVar₁_def, intervalDiffX_smul, ofReal_abs_mul_div, ← Finset.mul_sum,
    ← ENNReal.mul_iSup]

@[simp] theorem eLambdaVar₂_smul (c : ℝ) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₂ Λ (fun x y ↦ c * f x y) = ENNReal.ofReal |c| * eLambdaVar₂ Λ f :=
  eLambdaVar₁_smul c Λ (fun u v ↦ f v u)

@[simp] theorem eLambdaVar₁₂_smul (c : ℝ) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar₁₂ Λ (fun x y ↦ c * f x y) = ENNReal.ofReal |c| * eLambdaVar₁₂ Λ f := by
  simp only [eLambdaVar₁₂_def, rectDiff_smul, ofReal_abs_mul_div, ← Finset.mul_sum,
    ← ENNReal.mul_iSup]

@[simp] theorem eLambdaVar_smul (c : ℝ) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    eLambdaVar Λ (fun x y ↦ c * f x y) = ENNReal.ofReal |c| * eLambdaVar Λ f := by
  simp only [eLambdaVar_def, eLambdaVar₁_smul, eLambdaVar₂_smul, eLambdaVar₁₂_smul, mul_add]

@[simp] theorem ePartialLambdaVar_smul (c : ℝ) (Λ : ℕ → ℝ) (f : ℝ → ℝ → ℝ) :
    ePartialLambdaVar Λ (fun x y ↦ c * f x y) = ENNReal.ofReal |c| * ePartialLambdaVar Λ f := by
  simp only [ePartialLambdaVar_def, eLambdaVar₁_smul, eLambdaVar₂_smul, mul_add]

private lemma sum_ofReal_abs_add_div_le {α : Type*} (s : Finset α) (u v : α → ℝ) (d : α → ℝ≥0∞) :
    ∑ i ∈ s, ENNReal.ofReal |u i + v i| / d i ≤
      (∑ i ∈ s, ENNReal.ofReal |u i| / d i) + ∑ i ∈ s, ENNReal.ofReal |v i| / d i := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans
    ENNReal.ofReal_add_le) _

theorem eLambdaVar₁_add_le (Λ : ℕ → ℝ) (f g : ℝ → ℝ → ℝ) :
    eLambdaVar₁ Λ (f + g) ≤ eLambdaVar₁ Λ f + eLambdaVar₁ Λ g := by
  rw [eLambdaVar₁_le_iff]; intro y m E; simp only [intervalDiffX_add]
  exact le_trans (sum_ofReal_abs_add_div_le _ _ _ _)
    (add_le_add (sum_intervalDiffX_le_eLambdaVar₁ y E) (sum_intervalDiffX_le_eLambdaVar₁ y E))

theorem eLambdaVar₂_add_le (Λ : ℕ → ℝ) (f g : ℝ → ℝ → ℝ) :
    eLambdaVar₂ Λ (f + g) ≤ eLambdaVar₂ Λ f + eLambdaVar₂ Λ g :=
  eLambdaVar₁_add_le Λ (fun u v ↦ f v u) (fun u v ↦ g v u)

theorem eLambdaVar₁₂_add_le (Λ : ℕ → ℝ) (f g : ℝ → ℝ → ℝ) :
    eLambdaVar₁₂ Λ (f + g) ≤ eLambdaVar₁₂ Λ f + eLambdaVar₁₂ Λ g := by
  rw [eLambdaVar₁₂_le_iff]; intro m n E F
  have hstep : ∀ i : Fin m, ∑ j : Fin n, ENNReal.ofReal
      |rectDiff (f + g) (E.left i) (E.right i) (F.left j) (F.right j)| /
      (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1))) ≤
      (∑ j : Fin n, ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| /
        (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1)))) +
      ∑ j : Fin n, ENNReal.ofReal |rectDiff g (E.left i) (E.right i) (F.left j) (F.right j)| /
        (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1))) := fun i ↦ by
    simpa only [rectDiff_add] using sum_ofReal_abs_add_div_le Finset.univ
      (fun j ↦ rectDiff f (E.left i) (E.right i) (F.left j) (F.right j))
      (fun j ↦ rectDiff g (E.left i) (E.right i) (F.left j) (F.right j))
      (fun j ↦ ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1)))
  refine le_trans (Finset.sum_le_sum fun i _ ↦ hstep i) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (sum_rectDiff_le_eLambdaVar₁₂ E F) (sum_rectDiff_le_eLambdaVar₁₂ E F)

theorem ePartialLambdaVar_add_le (Λ : ℕ → ℝ) (f g : ℝ → ℝ → ℝ) :
    ePartialLambdaVar Λ (f + g) ≤ ePartialLambdaVar Λ f + ePartialLambdaVar Λ g := by
  simpa only [ePartialLambdaVar_def, add_add_add_comm] using
    add_le_add (eLambdaVar₁_add_le Λ f g) (eLambdaVar₂_add_le Λ f g)

theorem eLambdaVar_add_le (Λ : ℕ → ℝ) (f g : ℝ → ℝ → ℝ) :
    eLambdaVar Λ (f + g) ≤ eLambdaVar Λ f + eLambdaVar Λ g :=
  le_trans (add_le_add (ePartialLambdaVar_add_le Λ f g) (eLambdaVar₁₂_add_le Λ f g))
    (le_of_eq (by simp only [eLambdaVar_def, ePartialLambdaVar_def]; ac_rfl))

theorem ePartialLambdaVar_sub_le (Λ : ℕ → ℝ) (f g : ℝ → ℝ → ℝ) :
    ePartialLambdaVar Λ (f - g) ≤ ePartialLambdaVar Λ f + ePartialLambdaVar Λ g := by
  simpa only [sub_eq_add_neg, ePartialLambdaVar_neg] using ePartialLambdaVar_add_le Λ f (-g)

theorem isPartialLambdaBV_zero (Λ : ℕ → ℝ) :
    IsPartialLambdaBV Λ 0 := by simp [isPartialLambdaBV_def]

theorem IsPartialLambdaBV.neg {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} (hf : IsPartialLambdaBV Λ f) :
    IsPartialLambdaBV Λ (-f) := by
  simpa only [isPartialLambdaBV_def, ePartialLambdaVar_neg] using hf

theorem IsPartialLambdaBV.add {Λ : ℕ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : IsPartialLambdaBV Λ f) (hg : IsPartialLambdaBV Λ g) : IsPartialLambdaBV Λ (f + g) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (ePartialLambdaVar_add_le Λ f g)

theorem IsPartialLambdaBV.sub {Λ : ℕ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : IsPartialLambdaBV Λ f) (hg : IsPartialLambdaBV Λ g) : IsPartialLambdaBV Λ (f - g) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (ePartialLambdaVar_sub_le Λ f g)

theorem IsPartialLambdaBV.smul {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ} (c : ℝ) (hf : IsPartialLambdaBV Λ f) :
    IsPartialLambdaBV Λ (fun x y ↦ c * f x y) := by
  rw [isPartialLambdaBV_def, ePartialLambdaVar_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

private def shiftCollection {a b : ℝ} {m : ℕ} (E : NonoverlappingIntervals a b m)
    {r : ℕ} (hr : r ≤ m) : NonoverlappingIntervals a b (m - r) where
  left j := E.left ⟨r + j.1, by omega⟩
  right j := E.right ⟨r + j.1, by omega⟩
  lower_le_left j := E.lower_le_left _
  left_lt_right j := E.left_lt_right _
  right_le_upper j := E.right_le_upper _
  pairwise_disjoint j₁ j₂ hne :=
    E.pairwise_disjoint (fun h ↦ hne (Fin.ext (by simp [Fin.ext_iff] at h; omega)))

private lemma div_ofReal_mul (a : ℝ≥0∞) (x y : ℝ) :
    a / (ENNReal.ofReal x * ENNReal.ofReal y) = (a / ENNReal.ofReal x) / ENNReal.ofReal y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]

private lemma div_div_comm (a b c : ℝ≥0∞) : a / b / c = a / c / b := by
  simp only [div_eq_mul_inv, mul_right_comm]

private lemma sum_fin_div_le_of_shift {Λ : ℕ → ℝ} (hΛ : ∀ n ≥ 1, 0 < Λ n)
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (a : Fin m → ℝ≥0∞) {M₁ M₂ : ℝ≥0∞}
    (hsingle : ∀ i : Fin m, a i / ENNReal.ofReal (Λ k) ≤ M₁)
    (htail : ∀ hr : k - 1 ≤ m,
      ∑ j : Fin (m - (k - 1)), a ⟨(k - 1) + j.1, by omega⟩ /
        ENNReal.ofReal (shiftLambda Λ k (j.1 + 1)) ≤ M₂) :
    ∑ i : Fin m, a i / ENNReal.ofReal (Λ (i.1 + 1)) ≤
      (∑ r : Fin (k - 1), ENNReal.ofReal (Λ k) * M₁ / ENNReal.ofReal (Λ (r.1 + 1))) + M₂ := by
  classical
  have hk0 : ENNReal.ofReal (Λ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (hΛ k hk)).ne'
  have ha_le : ∀ i : Fin m, a i ≤ ENNReal.ofReal (Λ k) * M₁ := fun i ↦ by
    rw [mul_comm]; exact (ENNReal.div_le_iff hk0 ENNReal.ofReal_ne_top).mp (hsingle i)
  let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Λ k) * M₁ / ENNReal.ofReal (Λ (n + 1))
  have hhead : ∀ s : Finset (Fin m), (∀ i ∈ s, i.1 < k - 1) →
      ∑ i ∈ s, a i / ENNReal.ofReal (Λ (i.1 + 1)) ≤ ∑ r : Fin (k - 1), g r.1 := fun s hs ↦ by
    calc ∑ i ∈ s, a i / ENNReal.ofReal (Λ (i.1 + 1))
        ≤ ∑ i ∈ s, g i.1 := Finset.sum_le_sum fun i _ ↦ ENNReal.div_le_div_right (ha_le i) _
      _ = ∑ i ∈ s.attach, g i.1.1 := (Finset.sum_attach s (fun i ↦ g i.1)).symm
      _ = ∑ r ∈ s.attach.image (fun i ↦ (⟨i.1.1, hs i.1 i.2⟩ : Fin (k - 1))), g r.1 := by
          rw [Finset.sum_image (fun i _ j _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h)))]
      _ ≤ ∑ r : Fin (k - 1), g r.1 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  by_cases hm : m ≤ k - 1
  · exact (hhead Finset.univ fun i _ ↦ lt_of_lt_of_le i.2 hm).trans le_self_add
  · have hr : k - 1 ≤ m := le_of_not_ge hm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 < k - 1)]
    refine add_le_add (hhead _ fun _ hi ↦ (Finset.mem_filter.mp hi).2) ?_
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < k - 1),
        a i / ENNReal.ofReal (Λ (i.1 + 1)) =
        ∑ j : Fin (m - (k - 1)), a ⟨(k - 1) + j.1, by omega⟩ /
          ENNReal.ofReal (shiftLambda Λ k (j.1 + 1)) := by
      refine (Finset.sum_bij (fun (j : Fin (m - (k - 1))) _ ↦ (⟨(k - 1) + j.1, by omega⟩ : Fin m))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega))
        (fun i hi ↦ ⟨⟨i.1 - (k - 1), by have := (Finset.mem_filter.mp hi).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
        (fun j _ ↦ ?_)).symm
      simp only [shiftLambda_def, show k - 1 + (j.1 + 1) = (k - 1 + j.1) + 1 by omega]
    exact hbij ▸ htail hr

private lemma eLambdaVar₁_ne_top_of_shift {Λ : ℕ → ℝ} (hΛ : ∀ n ≥ 1, 0 < Λ n)
    {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ → ℝ} (h1 : eLambdaVar₁ (shiftLambda Λ k) f ≠ ⊤) :
    eLambdaVar₁ Λ f ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun r _ ↦
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1)
      (ENNReal.ofReal_pos.mpr (hΛ _ (Nat.succ_pos _))).ne', h1⟩)
    (eLambdaVar₁_le_iff.mpr fun y m E ↦ sum_fin_div_le_of_shift hΛ hk _ (fun i ↦ ?_) (fun hr ↦ ?_))
  · have hs := sum_intervalDiffX_le_eLambdaVar₁ (Λ := shiftLambda Λ k) (f := f) y
      (NonoverlappingIntervals.single (E.left i) (E.right i) (E.lower_le_left i)
        (E.left_lt_right i) (E.right_le_upper i))
    simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, NonoverlappingIntervals.single_left,
      NonoverlappingIntervals.single_right, shiftLambda_apply_one Λ hk] using hs
  · exact sum_intervalDiffX_le_eLambdaVar₁ (Λ := shiftLambda Λ k) (f := f) y (shiftCollection E hr)

private lemma eLambdaVar₁₂_row_le {Λ : ℕ → ℝ} (hΛ : ∀ n ≥ 1, 0 < Λ n)
    {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 2 * Real.pi) {n : ℕ} (F : IntervalCollection n) :
    ∑ j : Fin n, (ENNReal.ofReal |rectDiff f a b (F.left j) (F.right j)| / ENNReal.ofReal (Λ k)) /
      ENNReal.ofReal (Λ (j.1 + 1)) ≤
      (∑ r : Fin (k - 1), ENNReal.ofReal (Λ k) * eLambdaVar₁₂ (shiftLambda Λ k) f /
        ENNReal.ofReal (Λ (r.1 + 1))) + eLambdaVar₁₂ (shiftLambda Λ k) f := by
  refine sum_fin_div_le_of_shift hΛ hk _ (fun j ↦ ?_) (fun hr ↦ ?_)
  · have hs := sum_rectDiff_le_eLambdaVar₁₂ (Λ := shiftLambda Λ k) (f := f)
      (NonoverlappingIntervals.single a b ha hab hb)
      (NonoverlappingIntervals.single (F.left j) (F.right j) (F.lower_le_left j)
        (F.left_lt_right j) (F.right_le_upper j))
    simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, NonoverlappingIntervals.single_left,
      NonoverlappingIntervals.single_right, shiftLambda_apply_one Λ hk, div_ofReal_mul] using hs
  · have hs := sum_rectDiff_le_eLambdaVar₁₂ (Λ := shiftLambda Λ k) (f := f)
      (NonoverlappingIntervals.single a b ha hab hb) (shiftCollection F hr)
    simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, NonoverlappingIntervals.single_left,
      NonoverlappingIntervals.single_right, shiftLambda_apply_one Λ hk, div_ofReal_mul,
      shiftCollection] using hs

/-- Continuity in $\Lambda$-variation implies bounded $\Lambda$-variation for positive weights. -/
theorem IsContLambdaBV.isLambdaBV {Λ : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsContLambdaBV Λ f) (hΛ : ∀ k ≥ 1, 0 < Λ k) : IsLambdaBV Λ f := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf.eventually (Iio_mem_nhds ENNReal.zero_lt_top))
  set k := max N 1
  have hk : 1 ≤ k := le_max_right _ _
  have hk_ne : eLambdaVar (shiftLambda Λ k) f ≠ ⊤ := (hN k (le_max_left _ _)).ne
  have h1_ne : eLambdaVar₁ (shiftLambda Λ k) f ≠ ⊤ :=
    ne_top_of_le_ne_top hk_ne (le_self_add.trans le_self_add)
  have h2_ne : eLambdaVar₂ (shiftLambda Λ k) f ≠ ⊤ :=
    ne_top_of_le_ne_top hk_ne (le_add_self.trans le_self_add)
  have h12_ne : eLambdaVar₁₂ (shiftLambda Λ k) f ≠ ⊤ := ne_top_of_le_ne_top hk_ne le_add_self
  have hvar₁ : eLambdaVar₁ Λ f ≠ ⊤ := eLambdaVar₁_ne_top_of_shift hΛ hk h1_ne
  have hvar₂ : eLambdaVar₂ Λ f ≠ ⊤ := eLambdaVar₁_ne_top_of_shift hΛ hk (f := fun u v ↦ f v u) h2_ne
  let K₁₂ := (∑ r : Fin (k - 1), ENNReal.ofReal (Λ k) * eLambdaVar₁₂ (shiftLambda Λ k) f /
    ENNReal.ofReal (Λ (r.1 + 1))) + eLambdaVar₁₂ (shiftLambda Λ k) f
  have hK₁₂_ne : K₁₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun r _ ↦
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h12_ne)
      (ENNReal.ofReal_pos.mpr (hΛ _ (Nat.succ_pos _))).ne', h12_ne⟩
  have h12_flip : eLambdaVar₁₂ (shiftLambda Λ k) (fun u v ↦ f v u) ≤
      eLambdaVar₁₂ (shiftLambda Λ k) f := by
    rw [eLambdaVar₁₂_le_iff]; intro n m F E; rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_of_eq ?_)
      (sum_rectDiff_le_eLambdaVar₁₂ (Λ := shiftLambda Λ k) (f := f) E F)
    congr 1
    · congr 1; simp only [rectDiff_def]; ring_nf
    · exact mul_comm _ _
  have hvar₁₂ : eLambdaVar₁₂ Λ f ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_ne_top (s := Finset.univ)
      (f := fun r : Fin (k - 1) ↦ ENNReal.ofReal (Λ k) * K₁₂ /
        ENNReal.ofReal (Λ (r.1 + 1)))).mpr fun r _ ↦
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₁₂_ne)
        (ENNReal.ofReal_pos.mpr (hΛ _ (Nat.succ_pos _))).ne', hK₁₂_ne⟩)
      (eLambdaVar₁₂_le_iff.mpr fun m n E F ↦ ?_)
    have hrew : ∑ i : Fin m, ∑ j : Fin n,
        ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| /
          (ENNReal.ofReal (Λ (i.1 + 1)) * ENNReal.ofReal (Λ (j.1 + 1))) =
        ∑ i : Fin m, (∑ j : Fin n,
          ENNReal.ofReal |rectDiff f (E.left i) (E.right i) (F.left j) (F.right j)| /
            ENNReal.ofReal (Λ (j.1 + 1))) / ENNReal.ofReal (Λ (i.1 + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm (ENNReal.ofReal (Λ (i.1 + 1))), div_ofReal_mul]
    rw [hrew]
    refine sum_fin_div_le_of_shift hΛ hk _ (fun i ↦ ?_) (fun hr ↦ ?_)
    · rw [ENNReal.sum_div]
      have hrow := eLambdaVar₁₂_row_le hΛ hk f (E.left i) (E.right i)
        (E.lower_le_left i) (E.left_lt_right i) (E.right_le_upper i) F
      refine le_trans (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_) hrow
      exact div_div_comm _ _ _
    · simp_rw [ENNReal.sum_div]
      rw [Finset.sum_comm]
      have hcomm2 : ∑ x : Fin n, ∑ y : Fin (m - (k - 1)),
          ENNReal.ofReal |rectDiff f (E.left ⟨k - 1 + y.1, by omega⟩)
            (E.right ⟨k - 1 + y.1, by omega⟩) (F.left x) (F.right x)| /
            ENNReal.ofReal (Λ (x.1 + 1)) / ENNReal.ofReal (shiftLambda Λ k (y.1 + 1)) =
          ∑ x : Fin n, (∑ y : Fin (m - (k - 1)),
          ENNReal.ofReal |rectDiff f ((shiftCollection E hr).left y)
            ((shiftCollection E hr).right y) (F.left x) (F.right x)| /
            ENNReal.ofReal (shiftLambda Λ k (y.1 + 1))) / ENNReal.ofReal (Λ (x.1 + 1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [ENNReal.sum_div]
        exact Finset.sum_congr rfl fun y _ ↦ div_div_comm _ _ _
      rw [hcomm2]
      refine sum_fin_div_le_of_shift hΛ hk _ (fun j ↦ ?_) (fun hr' ↦ ?_)
      · rw [ENNReal.sum_div]
        have hs := sum_rectDiff_le_eLambdaVar₁₂ (Λ := shiftLambda Λ k) (f := f)
          (shiftCollection E hr) (NonoverlappingIntervals.single (F.left j) (F.right j)
            (F.lower_le_left j) (F.left_lt_right j) (F.right_le_upper j))
        simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, NonoverlappingIntervals.single_left,
          NonoverlappingIntervals.single_right, shiftLambda_apply_one Λ hk,
          div_ofReal_mul, div_div_comm _ (ENNReal.ofReal (Λ k))] using hs
      · simp_rw [ENNReal.sum_div]; rw [Finset.sum_comm]
        simpa only [← div_ofReal_mul, shiftCollection] using sum_rectDiff_le_eLambdaVar₁₂
          (Λ := shiftLambda Λ k) (f := f) (shiftCollection E hr) (shiftCollection F hr')
  rw [isLambdaBV_def, eLambdaVar_def]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hvar₁, hvar₂⟩, hvar₁₂⟩

end
end PartialLambdaBV
