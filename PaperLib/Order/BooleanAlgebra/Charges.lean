module

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.BooleanSubalgebra

import PaperLib.Order.BooleanAlgebra.Atomic
import PaperLib.Order.BooleanAlgebra.Sikorski
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Data.Finset.Sort

/-!
# Finitely Additive Charges and Extension Theorems on Boolean Algebras

This module develops the general theory of bounded nonnegative finitely additive measures (charges)
on arbitrary Boolean algebras `α`, together with probability charges, convex combinations,
localizations, Dirac charges, basis uniqueness, and the Bhaskara Rao–Bhaskara Rao / Horn–Tarski
extension theorems:

1. **Charges and Basic Calculus** (`BooleanAlgebra.Charge`, `BooleanAlgebra.Charge.IsProb`):
   nonnegative finitely additive functions `α → ℝ` vanishing at `⊥`, monotonicity, upper bound
   `μ a ≤ μ ⊤`, complementation `μ aᶜ = μ ⊤ - μ a`, inclusion–exclusion
   `μ (a ⊔ b) + μ (a ⊓ b) = μ a + μ b`, finite disjoint additivity, symmetric-difference Lipschitz
   bound, subalgebra restriction (`Charge.restrict`), lattice-homomorphism pullback
   (`Charge.comap`), nonnegative linear combinations (`Charge.comb`), localization
   (`Charge.localize`), Dirac charges from points of `StoneSpectrum α` (`Charge.dirac`), and
   uniqueness on a meet-closed generating basis (`Charge.eq_of_eq_on_basis`).
2. **Common Extension Theorem (Bhaskara Rao–Bhaskara Rao Theorem 3.6.1 & Corollary)**:
   `BooleanAlgebra.Charge.exists_common_extension_iff` characterizes simultaneous extendability of
   charges `μ₁ : Charge A` and `μ₂ : Charge B` on Boolean subalgebras `A, B : BooleanSubalgebra α`
   to `α` by the mutual order inequalities `(a : α) ≤ b → μ₁ a ≤ μ₂ b` and
   `(b : α) ≤ a → μ₂ b ≤ μ₁ a`, deduced via M. Riesz's cone extension theorem (`riesz_extension`)
   and layer-cake decomposition on `StoneSpectrum α`. For probability charges, one direction
   suffices (`BooleanAlgebra.Charge.exists_common_prob_extension_of_le`).
3. **One-Step Value-Prescribing Extension Theorem (Bhaskara Rao–Bhaskara Rao Theorem 3.3.3)**:
   `BooleanAlgebra.Charge.innerBound`, `BooleanAlgebra.Charge.outerBound`,
   `BooleanAlgebra.Charge.innerBound_le_outerBound`, and
   `BooleanAlgebra.Charge.exists_extension_eq_at` prove that a charge `μ : Charge B` extends to a
   charge `ν : Charge α` taking any prescribed value `d ∈ [innerBound B μ x, outerBound B μ x]` at
   `x : α`.
4. **Nontrivial Positive and Sharpness Witnesses**: concrete probability charges and
   incompatible-charge counterexamples on `Set (Fin 2)`.

## Main declarations

- `BooleanAlgebra.Charge`, `BooleanAlgebra.Charge.IsProb`, `BooleanAlgebra.Charge.restrict`,
  `BooleanAlgebra.Charge.comap`, `BooleanAlgebra.Charge.comb`, `BooleanAlgebra.Charge.localize`,
  `BooleanAlgebra.Charge.dirac`: finitely additive charges and basic operations.
- `BooleanAlgebra.Charge.eq_of_eq_on_basis`: uniqueness of charges agreeing on a meet-closed
  generating basis.
- `BooleanAlgebra.Charge.exists_common_extension_iff`,
  `BooleanAlgebra.Charge.exists_common_prob_extension_of_le`: Bhaskara Rao–Bhaskara Rao common
  extension theorem and probability-charge specialization.
- `BooleanAlgebra.Charge.innerBound`, `BooleanAlgebra.Charge.outerBound`,
  `BooleanAlgebra.Charge.innerBound_le_outerBound`,
  `BooleanAlgebra.Charge.exists_extension_eq_at`,
  `BooleanAlgebra.Charge.exists_extension`: Horn–Tarski / Bhaskara Rao–Bhaskara Rao extension
  theorem with prescribed value in `[innerBound, outerBound]`.
-/

@[expose] public section

namespace BooleanAlgebra

/-! ### 1. Charges, Basic Calculus, and Operations -/

/-- A bounded nonnegative finitely additive measure (charge) on a Boolean algebra `α`. -/
structure Charge (α : Type*) [BooleanAlgebra α] where
  /-- The underlying real-valued function on `α`. -/
  toFun : α → ℝ
  /-- The bottom element has charge `0`. -/
  map_bot' : toFun ⊥ = 0
  /-- Every element has nonnegative charge. -/
  nonneg' : ∀ a : α, 0 ≤ toFun a
  /-- Finite additivity on disjoint elements. -/
  map_sup_disjoint' : ∀ a b : α, Disjoint a b → toFun (a ⊔ b) = toFun a + toFun b

namespace Charge

section Basic

variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β]

/-- Coercion of a `Charge α` to a function `α → ℝ`. -/
instance instFunLike : FunLike (Charge α) α ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for charges on a Boolean algebra. -/
@[ext]
theorem ext {μ ν : Charge α} (h : ∀ a : α, μ a = ν a) : μ = ν :=
  DFunLike.ext μ ν h

/-- A charge assigns `0` to `⊥`. -/
@[simp, grind =]
theorem map_bot (μ : Charge α) : μ ⊥ = 0 := μ.map_bot'

/-- Every charge takes nonnegative values. -/
theorem apply_nonneg (μ : Charge α) (a : α) : 0 ≤ μ a := μ.nonneg' a

/-- Finite additivity on disjoint elements. -/
theorem map_sup_disjoint (μ : Charge α) {a b : α} (h : Disjoint a b) :
    μ (a ⊔ b) = μ a + μ b := μ.map_sup_disjoint' a b h

/-- Complement identity: `μ aᶜ = μ ⊤ - μ a`. -/
theorem map_compl (μ : Charge α) (a : α) : μ aᶜ = μ ⊤ - μ a := by
  have h := μ.map_sup_disjoint (a := a) (b := aᶜ) disjoint_compl_right
  rw [sup_compl_eq_top] at h; linarith

/-- Decomposition `μ a = μ (a ⊓ b) + μ (a \ b)`. -/
theorem map_inf_add_map_sdiff (μ : Charge α) (a b : α) : μ (a ⊓ b) + μ (a \ b) = μ a := by
  rw [← μ.map_sup_disjoint disjoint_inf_sdiff, sdiff_eq, ← inf_sup_left, sup_compl_eq_top,
    inf_top_eq]

/-- Set-difference formula: `μ (a \ b) = μ a - μ (a ⊓ b)`. -/
theorem map_sdiff (μ : Charge α) (a b : α) : μ (a \ b) = μ a - μ (a ⊓ b) := by
  linarith [μ.map_inf_add_map_sdiff a b]

/-- Monotonicity of a charge. -/
theorem mono (μ : Charge α) {a b : α} (h : a ≤ b) : μ a ≤ μ b := by
  have hdecomp := μ.map_inf_add_map_sdiff b a
  rw [inf_eq_right.mpr h] at hdecomp
  linarith [μ.apply_nonneg (b \ a)]

/-- Every charge value is bounded above by `μ ⊤`. -/
theorem le_top (μ : Charge α) (a : α) : μ a ≤ μ ⊤ :=
  μ.mono _root_.le_top

/-- Inclusion–exclusion identity: `μ (a ⊔ b) + μ (a ⊓ b) = μ a + μ b`. -/
theorem map_sup_add_map_inf (μ : Charge α) (a b : α) :
    μ (a ⊔ b) + μ (a ⊓ b) = μ a + μ b := by
  have h1 := μ.map_sup_disjoint (a := a) (b := b \ a) disjoint_sdiff_self_right
  rw [sup_sdiff_self_right] at h1
  have h2 := μ.map_sdiff b a
  rw [inf_comm] at h2; linarith

/-- Subadditivity of a charge: `μ (a ⊔ b) ≤ μ a + μ b`. -/
theorem map_sup_le (μ : Charge α) (a b : α) : μ (a ⊔ b) ≤ μ a + μ b := by
  linarith [μ.map_sup_add_map_inf a b, μ.apply_nonneg (a ⊓ b)]

/-- If `μ b = μ ⊤`, then intersecting with `b` leaves the charge unchanged. -/
theorem map_inf_of_eq_top (μ : Charge α) {a b : α} (hb : μ b = μ ⊤) :
    μ (a ⊓ b) = μ a := by
  have hbc : μ bᶜ = 0 := by rw [μ.map_compl, hb, sub_self]
  have hle : a \ b ≤ bᶜ := by rw [sdiff_eq]; exact inf_le_right
  have hdiff : μ (a \ b) = 0 := le_antisymm ((μ.mono hle).trans_eq hbc) (μ.apply_nonneg _)
  linarith [μ.map_inf_add_map_sdiff a b]

/-- Finite additivity on a pairwise disjoint finset family. -/
theorem map_finset_sup_disjoint {ι : Type*} (μ : Charge α) (s : Finset ι) (g : ι → α)
    (hdisj : (s : Set ι).PairwiseDisjoint g) :
    μ (s.sup g) = ∑ i ∈ s, μ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hdisj_i₀ : Disjoint (g i₀) (s.sup g) := Finset.disjoint_sup_right.mpr fun j hj ↦
      hdisj (Finset.mem_insert_self i₀ s) (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi₀).symm
    rw [Finset.sup_insert, μ.map_sup_disjoint hdisj_i₀, Finset.sum_insert hi₀,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s)))]

/-- Finite subadditivity of a charge. -/
theorem map_finset_sup_le {ι : Type*} (μ : Charge α) (s : Finset ι) (g : ι → α) :
    μ (s.sup g) ≤ ∑ i ∈ s, μ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi₀]
    linarith [μ.map_sup_le (g i₀) (s.sup g), ih]

/-- Symmetric-difference Lipschitz bound: `|μ a - μ b| ≤ μ ((a \ b) ⊔ (b \ a))`. -/
theorem abs_sub_le_symmDiff (μ : Charge α) (a b : α) :
    |μ a - μ b| ≤ μ ((a \ b) ⊔ (b \ a)) := by
  have ha := μ.map_inf_add_map_sdiff a b
  have hb := μ.map_inf_add_map_sdiff b a
  rw [inf_comm] at hb
  have hsymm := μ.map_sup_disjoint (a := a \ b) (b := b \ a) disjoint_sdiff_sdiff
  rw [abs_le]
  constructor <;> linarith [μ.apply_nonneg (a \ b), μ.apply_nonneg (b \ a)]

/-- A charge `μ` is a probability charge when `μ ⊤ = 1`. -/
def IsProb (μ : Charge α) : Prop := μ ⊤ = 1

/-- Definitional equality for `Charge.IsProb`. -/
theorem isProb_def (μ : Charge α) : μ.IsProb = (μ ⊤ = 1) := rfl

/-- Unfolding equivalence for `Charge.IsProb`. -/
@[simp, grind =]
theorem isProb_iff {μ : Charge α} : μ.IsProb ↔ μ ⊤ = 1 := Iff.rfl

/-- Values of a probability charge lie in `[0, 1]`. -/
theorem IsProb.apply_mem_Icc {μ : Charge α} (h : μ.IsProb) (a : α) :
    μ a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨μ.apply_nonneg a, (μ.le_top a).trans_eq h⟩

/-- For a probability charge, `μ aᶜ = 1 - μ a`. -/
theorem IsProb.map_compl {μ : Charge α} (h : μ.IsProb) (a : α) : μ aᶜ = 1 - μ a := by
  rw [Charge.map_compl, h]

/-- Pullback of a charge along a bounded lattice homomorphism. -/
def comap (f : BoundedLatticeHom β α) (μ : Charge α) : Charge β where
  toFun b := μ (f b)
  map_bot' := by rw [BotHomClass.map_bot f, μ.map_bot]
  nonneg' b := μ.apply_nonneg (f b)
  map_sup_disjoint' b₁ b₂ h := by
    rw [map_sup]
    exact μ.map_sup_disjoint
      (by rw [disjoint_iff, ← map_inf, disjoint_iff.mp h, BotHomClass.map_bot f])

/-- Definitional equality for `Charge.comap`. -/
theorem comap_def (f : BoundedLatticeHom β α) (μ : Charge α) :
    (μ.comap f).toFun = fun b ↦ μ (f b) := rfl

/-- Evaluation of `Charge.comap`. -/
@[simp, grind =]
theorem comap_apply (f : BoundedLatticeHom β α) (μ : Charge α) (b : β) :
    μ.comap f b = μ (f b) := rfl

/-- Pullback preserves probability charges. -/
theorem IsProb.comap {μ : Charge α} (h : μ.IsProb) (f : BoundedLatticeHom β α) :
    (μ.comap f).IsProb := by
  rw [isProb_iff, comap_apply, map_top]
  exact h

/-- Restriction of a charge `μ : Charge α` to a Boolean subalgebra `B : BooleanSubalgebra α`. -/
def restrict (B : BooleanSubalgebra α) (μ : Charge α) : Charge B :=
  μ.comap B.subtype

/-- Definitional equality for `Charge.restrict`. -/
theorem restrict_def (B : BooleanSubalgebra α) (μ : Charge α) :
    μ.restrict B = μ.comap B.subtype := rfl

/-- Evaluation of `Charge.restrict`. -/
@[simp, grind =]
theorem restrict_apply (B : BooleanSubalgebra α) (μ : Charge α) (b : B) :
    μ.restrict B b = μ b := rfl

/-- Restriction preserves probability charges. -/
theorem IsProb.restrict {μ : Charge α} (h : μ.IsProb) (B : BooleanSubalgebra α) :
    (μ.restrict B).IsProb := h.comap B.subtype

/-- Nonnegative linear combination `r * μ + s * ν` of two charges. -/
def comb (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (μ ν : Charge α) : Charge α where
  toFun a := r * μ a + s * ν a
  map_bot' := by simp
  nonneg' a := add_nonneg (mul_nonneg hr (μ.apply_nonneg a)) (mul_nonneg hs (ν.apply_nonneg a))
  map_sup_disjoint' a b h := by rw [μ.map_sup_disjoint h, ν.map_sup_disjoint h]; ring

/-- Definitional equality for `Charge.comb`. -/
theorem comb_def (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (μ ν : Charge α) :
    (comb r s hr hs μ ν).toFun = fun a ↦ r * μ a + s * ν a := rfl

/-- Evaluation of `Charge.comb`. -/
@[simp, grind =]
theorem comb_apply (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (μ ν : Charge α) (a : α) :
    comb r s hr hs μ ν a = r * μ a + s * ν a := rfl

/-- Convex combination of probability charges is a probability charge. -/
theorem IsProb.comb {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1)
    {μ ν : Charge α} (hμ : μ.IsProb) (hν : ν.IsProb) :
    (comb r s hr hs μ ν).IsProb := by
  rw [isProb_iff, comb_apply, isProb_iff.mp hμ, isProb_iff.mp hν]
  linarith

/-- Localization (conditioning) of a charge `μ` to an element `c : α` of positive charge. -/
noncomputable def localize (μ : Charge α) (c : α) (hc : 0 < μ c) : Charge α where
  toFun a := μ (a ⊓ c) / μ c
  map_bot' := by simp
  nonneg' a := div_nonneg (μ.apply_nonneg _) hc.le
  map_sup_disjoint' a b h := by
    rw [inf_sup_right, μ.map_sup_disjoint (h.mono inf_le_left inf_le_left), add_div]

/-- Definitional equality for `Charge.localize`. -/
theorem localize_def (μ : Charge α) (c : α) (hc : 0 < μ c) :
    (μ.localize c hc).toFun = fun a ↦ μ (a ⊓ c) / μ c := rfl

/-- Evaluation of `Charge.localize`. -/
@[simp, grind =]
theorem localize_apply (μ : Charge α) (c : α) (hc : 0 < μ c) (a : α) :
    μ.localize c hc a = μ (a ⊓ c) / μ c := rfl

/-- Every localization is a probability charge. -/
theorem localize_isProb (μ : Charge α) (c : α) (hc : 0 < μ c) :
    (μ.localize c hc).IsProb := by
  simp [IsProb, div_self hc.ne']

/-- The Dirac probability charge concentrated at a point `U : StoneSpectrum α`. -/
noncomputable def dirac (U : StoneSpectrum α) : Charge α where
  toFun a := by classical exact if a ∈ U then 1 else 0
  map_bot' := by classical simp
  nonneg' a := by classical split_ifs <;> norm_num
  map_sup_disjoint' a b h := by
    classical
    by_cases ha : a ∈ U
    · have hb : b ∉ U := fun hb ↦
        StoneSpectrum.bot_notMem U
          ((disjoint_iff.mp h) ▸ StoneSpectrum.inf_mem_iff.mpr ⟨ha, hb⟩)
      simp [ha, hb, U.mem_of_le le_sup_left ha]
    · by_cases hb : b ∈ U
      · simp [ha, hb, U.mem_of_le le_sup_right hb]
      · have hab : a ⊔ b ∉ U := fun hsup ↦ (U.sup_mem_iff.mp hsup).elim ha hb
        simp [ha, hb, hab]

/-- Evaluation of `Charge.dirac` when `a ∈ U`. -/
@[simp]
theorem dirac_apply_of_mem (U : StoneSpectrum α) {a : α} (ha : a ∈ U) :
    dirac U a = 1 := by
  classical
  change (if a ∈ U then (1 : ℝ) else 0) = 1
  exact ite_eq_left ha

/-- Evaluation of `Charge.dirac` when `a ∉ U`. -/
@[simp]
theorem dirac_apply_of_notMem (U : StoneSpectrum α) {a : α} (ha : a ∉ U) :
    dirac U a = 0 := by
  classical
  change (if a ∈ U then (1 : ℝ) else 0) = 0
  exact ite_eq_right ha

/-- Every Dirac charge is a probability charge. -/
theorem dirac_isProb (U : StoneSpectrum α) : (dirac U).IsProb :=
  dirac_apply_of_mem U (StoneSpectrum.top_mem U)

/-- **Basis Uniqueness Lemma**: if `ℬ : Set α` is closed under binary meets and every `a : α` is a
finite join of elements of `ℬ`, then any two charges agreeing on `ℬ` are equal. -/
theorem eq_of_eq_on_basis {μ ν : Charge α} {ℬ : Set α}
    (hinf : ∀ x ∈ ℬ, ∀ y ∈ ℬ, x ⊓ y ∈ ℬ)
    (hgen : ∀ a : α, ∃ s : Finset α, (s : Set α) ⊆ ℬ ∧ s.sup id = a)
    (heq : ∀ x ∈ ℬ, μ x = ν x) : μ = ν := by
  classical
  have hsup : ∀ (n : ℕ) (s : Finset α), s.card ≤ n → (s : Set α) ⊆ ℬ →
      μ (s.sup id) = ν (s.sup id) := by
    intro n
    induction n with
    | zero =>
      intro s hs _
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs)]; simp
    | succ n ih =>
      intro s hs hsub
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · let t : Finset α := s.erase x
        have hst : insert x t = s := Finset.insert_erase hx
        have hxt : x ∉ t := Finset.notMem_erase x s
        have hcard_t : t.card ≤ n := by
          have h1 : t.card + 1 = s.card := by rw [← hst, Finset.card_insert_of_notMem hxt]
          omega
        have hxℬ : x ∈ ℬ := hsub (Finset.mem_coe.mpr hx)
        have htℬ : (t : Set α) ⊆ ℬ :=
          (Finset.coe_subset.mpr (Finset.erase_subset x s)).trans hsub
        let t' : Finset α := t.image (fun y ↦ x ⊓ y)
        have ht'ℬ : (t' : Set α) ⊆ ℬ := by
          intro z hz
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y, hy, rfl⟩
          exact hinf x hxℬ y (htℬ (Finset.mem_coe.mpr hy))
        have ht'_sup : t'.sup id = x ⊓ t.sup id := by
          rw [Finset.sup_image, Function.id_comp, Finset.sup_inf_distrib_left]; rfl
        have hμ_ie := μ.map_sup_add_map_inf x (t.sup id)
        have hν_ie := ν.map_sup_add_map_inf x (t.sup id)
        rw [← hst, Finset.sup_insert, id_eq]
        have hx_eq : μ x = ν x := heq x hxℬ
        have ht_eq : μ (t.sup id) = ν (t.sup id) := ih t hcard_t htℬ
        have hinf_eq : μ (x ⊓ t.sup id) = ν (x ⊓ t.sup id) := by
          rw [← ht'_sup]; exact ih t' (Finset.card_image_le.trans hcard_t) ht'ℬ
        linarith
  ext a
  obtain ⟨s, hsℬ, rfl⟩ := hgen a
  exact hsup s.card s le_rfl hsℬ

end Basic

/-! ### 2. Simple-Function Calculus on `StoneSpectrum` and Extension Theorems -/

section Extensions

variable {α : Type*} [BooleanAlgebra α]

private noncomputable def stoneInd (a : α) : StoneSpectrum α → ℝ :=
  fun U ↦ by classical exact if a ∈ U then 1 else 0

private lemma stoneInd_bot : stoneInd (⊥ : α) = 0 := by
  ext U; classical simp [stoneInd]

private lemma stoneInd_top : stoneInd (⊤ : α) = fun _ ↦ 1 := by
  ext U; classical simp [stoneInd]

private lemma stoneInd_sup_disjoint {a b : α} (h : Disjoint a b) :
    stoneInd (a ⊔ b) = stoneInd a + stoneInd b := by
  ext U; classical
  simp only [stoneInd, Pi.add_apply]
  by_cases ha : a ∈ U
  · have hb : b ∉ U := fun hb ↦
      StoneSpectrum.bot_notMem U
        ((disjoint_iff.mp h) ▸ StoneSpectrum.inf_mem_iff.mpr ⟨ha, hb⟩)
    simp [ha, hb, U.mem_of_le le_sup_left ha]
  · by_cases hb : b ∈ U
    · simp [ha, hb, U.mem_of_le le_sup_right hb]
    · have hab : a ⊔ b ∉ U := fun hsup ↦ (U.sup_mem_iff.mp hsup).elim ha hb
      simp [ha, hb, hab]

private lemma stoneInd_finset_sup_disjoint {ι : Type*} (s : Finset ι) (g : ι → α)
    (hdisj : (s : Set ι).PairwiseDisjoint g) :
    stoneInd (s.sup g) = ∑ i ∈ s, stoneInd (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stoneInd_bot]
  | insert i₀ s hi₀ ih =>
    have hdisj_i₀ : Disjoint (g i₀) (s.sup g) := Finset.disjoint_sup_right.mpr fun j hj ↦
      hdisj (Finset.mem_insert_self i₀ s) (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi₀).symm
    rw [Finset.sup_insert, stoneInd_sup_disjoint hdisj_i₀, Finset.sum_insert hi₀,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s)))]

private lemma exists_mem_stoneSpectrum_of_ne_bot {a : α} (ha : a ≠ ⊥) :
    ∃ U : StoneSpectrum α, a ∈ U := by
  by_contra h; push Not at h
  have hsub : StoneSpectrum.basicSet a = StoneSpectrum.basicSet (⊥ : α) := by
    ext U; simp only [StoneSpectrum.mem_basicSet, StoneSpectrum.bot_notMem, iff_false]; exact h U
  exact ha (StoneSpectrum.setEmbedding_injective hsub)

private lemma exists_mem_notMem_of_not_le {a b : α} (h : ¬ a ≤ b) :
    ∃ U : StoneSpectrum α, a ∈ U ∧ b ∉ U := by
  have hne : a \ b ≠ ⊥ := fun hbot ↦ h (sdiff_eq_bot_iff.mp hbot)
  obtain ⟨U, hU⟩ := exists_mem_stoneSpectrum_of_ne_bot hne
  rw [StoneSpectrum.sdiff_mem_iff] at hU
  exact ⟨U, hU.1, hU.2⟩

private noncomputable def subSpan (B : BooleanSubalgebra α) :
    Submodule ℝ (StoneSpectrum α → ℝ) :=
  Submodule.span ℝ (Set.range fun b : B ↦ stoneInd (b : α))

private lemma stoneInd_mem_subSpan {B : BooleanSubalgebra α} (b : B) :
    stoneInd (b : α) ∈ subSpan B :=
  Submodule.subset_span ⟨b, rfl⟩

private lemma coe_finset_sup_subalgebra {ι : Type*} {B : BooleanSubalgebra α}
    (s : Finset ι) (g : ι → B) :
    ((s.sup g : B) : α) = s.sup (fun i ↦ (g i : α)) := by
  have h := map_finset_sup B.subtype s g
  exact h

/-- Every `f ∈ subSpan B` can be written on a finite pairwise disjoint partition of `⊤` in `B`. -/
private lemma exists_partition_repr {B : BooleanSubalgebra α} {f : StoneSpectrum α → ℝ}
    (hf : f ∈ subSpan B) :
    ∃ (n : ℕ) (p : Fin n → B) (c : Fin n → ℝ),
      Pairwise (Function.onFun Disjoint p) ∧
      Finset.univ.sup p = ⊤ ∧
      f = ∑ i : Fin n, c i • stoneInd (p i : α) := by
  classical
  rw [subSpan, Finsupp.mem_span_range_iff_exists_finsupp] at hf
  rcases hf with ⟨coeff, hcoeff⟩
  let S : Finset B := coeff.support
  let m : ℕ := S.card
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : Fin m → B := fun j ↦ (e j).1
  let eqv : Fin (2 ^ m) ≃ (Fin m → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  let p : Fin (2 ^ m) → B := fun i ↦ BooleanAlgebra.minterm x (eqv i)
  have hdisj : Pairwise (Function.onFun Disjoint p) := fun i₁ i₂ hne ↦
    BooleanAlgebra.disjoint_minterm_of_ne x (fun h ↦ hne (eqv.injective h))
  have hsup : Finset.univ.sup p = ⊤ := by
    rw [← BooleanAlgebra.sup_univ_minterm x]
    exact le_antisymm
      (Finset.sup_le fun _ _ ↦ Finset.le_sup (f := BooleanAlgebra.minterm x) (Finset.mem_univ _))
      (Finset.sup_le fun ε _ ↦
        (show BooleanAlgebra.minterm x ε = p (eqv.symm ε) by simp [p]) ▸
          Finset.le_sup (f := p) (Finset.mem_univ _))
  have hx_eq : ∀ j : Fin m, x j = (Finset.univ.filter fun i : Fin (2 ^ m) ↦ eqv i j = true).sup p :=
    fun j ↦ by
      rw [BooleanAlgebra.eq_sup_filter_minterm x j]
      refine le_antisymm (Finset.sup_le fun ε hε ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
      · exact (show BooleanAlgebra.minterm x ε = p (eqv.symm ε) by simp [p]) ▸
          Finset.le_sup (f := p) (by simpa using (Finset.mem_filter.mp hε).2)
      · exact Finset.le_sup (f := BooleanAlgebra.minterm x)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
  have hind_x : ∀ j : Fin m, stoneInd (x j : α) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ m) ↦ eqv i j = true), stoneInd (p i : α) := by
    intro j
    rw [show (x j : α) = (Finset.univ.filter fun i : Fin (2 ^ m) ↦ eqv i j = true).sup
        (fun i ↦ (p i : α)) by rw [← coe_finset_sup_subalgebra, ← hx_eq j]]
    refine stoneInd_finset_sup_disjoint _ _ fun i₁ _ i₂ _ hne ↦ ?_
    change Disjoint (B.subtype (p i₁)) (B.subtype (p i₂))
    rw [disjoint_iff, ← map_inf B.subtype, disjoint_iff.mp (hdisj hne), BotHomClass.map_bot]
  let c : Fin (2 ^ m) → ℝ := fun i ↦ ∑ j : Fin m, if eqv i j = true then coeff (x j) else 0
  refine ⟨2 ^ m, p, c, hdisj, hsup, ?_⟩
  rw [← hcoeff]
  have hsum_S : ∑ b ∈ coeff.support, coeff b • stoneInd (b : α) =
      ∑ j : Fin m, coeff (x j) • stoneInd (x j : α) := by
    rw [← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e (fun b : S ↦ coeff b.1 • stoneInd (b.1 : α))).symm
  calc coeff.sum (fun b r ↦ r • stoneInd (b : α))
      = ∑ j : Fin m, coeff (x j) • stoneInd (x j : α) := hsum_S
    _ = ∑ j : Fin m, ∑ i : Fin (2 ^ m),
          (if eqv i j = true then coeff (x j) else 0) • stoneInd (p i : α) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hind_x j, Finset.smul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    _ = ∑ i : Fin (2 ^ m), c i • stoneInd (p i : α) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ by
          ext U; simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]

private lemma partition_sum_eval {B : BooleanSubalgebra α} {n : ℕ} (p : Fin n → B)
    (c : Fin n → ℝ) (hdisj : Pairwise (Function.onFun Disjoint p)) {i₀ : Fin n}
    {U : StoneSpectrum α} (hU : (p i₀ : α) ∈ U) :
    (∑ i : Fin n, c i • stoneInd (p i : α)) U = c i₀ := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stoneInd]
  rw [Finset.sum_eq_single i₀]
  · simp [hU]
  · intro i _ hi
    have hnot : (p i : α) ∉ U := fun hiU ↦ by
      have hbot : (p i : α) ⊓ (p i₀ : α) = ⊥ := by
        change B.subtype (p i) ⊓ B.subtype (p i₀) = ⊥
        rw [← map_inf B.subtype, disjoint_iff.mp (hdisj hi), BotHomClass.map_bot]
      exact StoneSpectrum.bot_notMem U (hbot ▸ StoneSpectrum.inf_mem_iff.mpr ⟨hiU, hU⟩)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma partition_sum_le_of_le {A B : BooleanSubalgebra α}
    (μ₁ : Charge A) (μ₂ : Charge B)
    (hle : ∀ (a : A) (b : B), (a : α) ≤ (b : α) → μ₁ a ≤ μ₂ b)
    (htop : μ₁ ⊤ = μ₂ ⊤)
    {n m : ℕ} (p : Fin n → A) (c : Fin n → ℝ)
    (hp_disj : Pairwise (Function.onFun Disjoint p)) (hp_sup : Finset.univ.sup p = ⊤)
    (q : Fin m → B) (d : Fin m → ℝ)
    (hq_disj : Pairwise (Function.onFun Disjoint q)) (hq_sup : Finset.univ.sup q = ⊤)
    (hpt : ∀ U : StoneSpectrum α,
      (∑ i : Fin n, c i • stoneInd (p i : α)) U ≤ (∑ j : Fin m, d j • stoneInd (q j : α)) U) :
    ∑ i : Fin n, c i * μ₁ (p i) ≤ ∑ j : Fin m, d j * μ₂ (q j) := by
  classical
  let vals : Finset ℝ := (Finset.univ.image c) ∪ (Finset.univ.image d)
  rcases vals.eq_empty_or_nonempty with hempty | hne
  · have : IsEmpty (Fin n) := ⟨fun i ↦ by
      have : c i ∈ vals := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp [hempty] at this⟩
    have : IsEmpty (Fin m) := ⟨fun j ↦ by
      have : d j ∈ vals := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp [hempty] at this⟩
    simp
  · let L : List ℝ := vals.sort (· ≤ ·)
    have hL_ne : L ≠ [] := fun h0 ↦ by
      have h1 := vals.sort_toFinset (· ≤ ·)
      rw [show vals.sort (· ≤ ·) = [] from h0] at h1
      exact hne.ne_empty (by simpa using h1.symm)
    have hL_sorted : L.Pairwise (· < ·) := (vals.sortedLT_sort).pairwise
    have hL_mem : ∀ r : ℝ, r ∈ L ↔ r ∈ vals := fun _ ↦ vals.mem_sort (· ≤ ·)
    have layerCake : ∀ (t₀ : ℝ) (ts : List ℝ), (t₀ :: ts).Pairwise (· < ·) →
        ∀ r ∈ t₀ :: ts,
          r = t₀ + ∑ k : Fin ts.length,
            (((t₀ :: ts)[k.1 + 1]'(by simp)) -
              ((t₀ :: ts)[k.1]'(Nat.lt_succ_of_lt k.isLt))) *
              (if (t₀ :: ts)[k.1 + 1]'(by simp) ≤ r then (1 : ℝ) else 0) := by
      intro t₀ ts
      induction ts generalizing t₀ with
      | nil => intro _ r hr; simp only [List.mem_singleton] at hr; simp [hr]
      | cons t₁ ts' ih =>
        intro hpair r hr
        have hlt01 : t₀ < t₁ := (List.pairwise_cons.mp hpair).1 t₁ List.mem_cons_self
        have hpair' : (t₁ :: ts').Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
        have hsum_split :
            (∑ k : Fin (t₁ :: ts').length,
              (((t₀ :: t₁ :: ts')[k.1 + 1]'(by simp; omega)) -
                ((t₀ :: t₁ :: ts')[k.1]'(Nat.lt_succ_of_lt k.isLt))) *
                (if (t₀ :: t₁ :: ts')[k.1 + 1]'(by simp; omega) ≤ r then (1 : ℝ) else 0)) =
            (t₁ - t₀) * (if t₁ ≤ r then (1 : ℝ) else 0) +
            ∑ k : Fin ts'.length,
              (((t₁ :: ts')[k.1 + 1]'(by simp)) -
                ((t₁ :: ts')[k.1]'(Nat.lt_succ_of_lt k.isLt))) *
                (if (t₁ :: ts')[k.1 + 1]'(by simp) ≤ r then (1 : ℝ) else 0) :=
          Fin.sum_univ_succ (n := ts'.length) (fun k : Fin (ts'.length + 1) ↦
            (((t₀ :: t₁ :: ts')[k.1 + 1]'(by simp; omega)) -
              ((t₀ :: t₁ :: ts')[k.1]'(Nat.lt_succ_of_lt k.isLt))) *
              (if (t₀ :: t₁ :: ts')[k.1 + 1]'(by simp; omega) ≤ r then (1 : ℝ) else 0))
        rw [hsum_split]
        rcases List.mem_cons.mp hr with rfl | hr'
        · have hzero : ∑ k : Fin ts'.length,
              (((t₁ :: ts')[k.1 + 1]'(by simp)) - ((t₁ :: ts')[k.1]'(Nat.lt_succ_of_lt k.isLt))) *
                (if (t₁ :: ts')[k.1 + 1]'(by simp) ≤ r then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hlt : r < (t₁ :: ts')[k.1 + 1]'(by simp) :=
              (List.pairwise_cons.mp hpair).1 _ (List.getElem_mem _)
            rw [ite_eq_right (not_le.mpr hlt), mul_zero]
          rw [hzero, ite_eq_right (not_le.mpr hlt01)]; ring
        · have hle1r : t₁ ≤ r := (List.mem_cons.mp hr').elim (fun h ↦ h ▸ le_rfl)
            fun hr'' ↦ ((List.pairwise_cons.mp hpair').1 r hr'').le
          have hih := ih t₁ hpair' r hr'
          simp only [hle1r, ↓reduceIte, mul_one]; linarith
    have expand : ∀ {C : BooleanSubalgebra α} (μ : Charge C) {l : ℕ} (r : Fin l → C)
        (v : Fin l → ℝ), Pairwise (Function.onFun Disjoint r) → Finset.univ.sup r = ⊤ →
        ∀ (t₀ : ℝ) (ts : List ℝ), (t₀ :: ts).Pairwise (· < ·) → (∀ i, v i ∈ t₀ :: ts) →
        ∑ i : Fin l, v i * μ (r i) =
          t₀ * μ ⊤ + ∑ k : Fin ts.length,
            (((t₀ :: ts)[k.1 + 1]'(by simp)) - ((t₀ :: ts)[k.1]'(Nat.lt_succ_of_lt k.isLt))) *
              μ ((Finset.univ.filter fun i : Fin l ↦
                (t₀ :: ts)[k.1 + 1]'(by simp) ≤ v i).sup r) := by
      intro C μ l r v hrd hrs t₀ ts hps hmem
      have htop_sum : ∑ i : Fin l, μ (r i) = μ ⊤ := by
        rw [← hrs]; exact (μ.map_finset_sup_disjoint Finset.univ r fun i _ j _ h ↦ hrd h).symm
      have hstep : ∀ i : Fin l, v i * μ (r i) = t₀ * μ (r i) + ∑ k : Fin ts.length,
          (((t₀ :: ts)[k.1 + 1]'(by simp)) - ((t₀ :: ts)[k.1]'(Nat.lt_succ_of_lt k.isLt))) *
            ((if (t₀ :: ts)[k.1 + 1]'(by simp) ≤ v i then (1 : ℝ) else 0) * μ (r i)) := by
        intro i; conv_lhs => rw [layerCake t₀ ts hps (v i) (hmem i)]
        rw [add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, htop_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, μ.map_finset_sup_disjoint _ r fun i _ j _ h ↦ hrd h, Finset.sum_filter]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    cases hL : L with
    | nil => exact absurd hL hL_ne
    | cons t₀ ts =>
      rw [hL] at hL_sorted
      rw [expand μ₁ p c hp_disj hp_sup t₀ ts hL_sorted fun i ↦ (hL ▸ hL_mem (c i)).mpr
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
          expand μ₂ q d hq_disj hq_sup t₀ ts hL_sorted fun j ↦ (hL ▸ hL_mem (d j)).mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), htop]
      refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
      have hdiff_nonneg : 0 ≤ ((t₀ :: ts)[k.1 + 1]'(by simp)) -
          ((t₀ :: ts)[k.1]'(Nat.lt_succ_of_lt k.isLt)) := by
        have hlt := List.pairwise_iff_getElem.mp hL_sorted k.1 (k.1 + 1)
          (Nat.lt_succ_of_lt k.isLt) (by simp) (Nat.lt_succ_self k.1)
        linarith
      refine mul_le_mul_of_nonneg_left (hle _ _ ?_) hdiff_nonneg
      let t := (t₀ :: ts)[k.1 + 1]'(by simp)
      by_contra hnotle
      obtain ⟨U, hUa, hUb⟩ := exists_mem_notMem_of_not_le hnotle
      rw [coe_finset_sup_subalgebra, StoneSpectrum.finsetSup_mem_iff] at hUa
      obtain ⟨i₀, hi₀f, hi₀U⟩ := hUa
      have htopU : Finset.univ.sup (fun j ↦ (q j : α)) ∈ U := by
        rw [← coe_finset_sup_subalgebra, hq_sup]; exact StoneSpectrum.top_mem U
      obtain ⟨j₀, -, hj₀U⟩ := StoneSpectrum.finsetSup_mem_iff.mp htopU
      have hle_pt := hpt U
      rw [partition_sum_eval p c hp_disj hi₀U, partition_sum_eval q d hq_disj hj₀U] at hle_pt
      have hj₀f : j₀ ∈ Finset.univ.filter (fun j : Fin m ↦ t ≤ d j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi₀f).2.trans hle_pt⟩
      rw [coe_finset_sup_subalgebra, StoneSpectrum.finsetSup_mem_iff] at hUb
      exact hUb ⟨j₀, hj₀f, hj₀U⟩

private lemma toSubSpan_exists_val {B : BooleanSubalgebra α} (μ : Charge B) (f : subSpan B) :
    ∃ r : ℝ, ∀ (n : ℕ) (p : Fin n → B) (c : Fin n → ℝ),
      Pairwise (Function.onFun Disjoint p) → Finset.univ.sup p = ⊤ →
      f.1 = ∑ i : Fin n, c i • stoneInd (p i : α) →
      r = ∑ i : Fin n, c i * μ (p i) := by
  obtain ⟨n₀, p₀, c₀, hd₀, hs₀, hf₀⟩ := exists_partition_repr f.2
  refine ⟨∑ i : Fin n₀, c₀ i * μ (p₀ i), fun n p c hd hs hf ↦ le_antisymm ?_ ?_⟩
  · exact partition_sum_le_of_le μ μ (fun _ _ h ↦ μ.mono h) rfl p₀ c₀ hd₀ hs₀ p c hd hs
      fun U ↦ by rw [← hf₀, ← hf]
  · exact partition_sum_le_of_le μ μ (fun _ _ h ↦ μ.mono h) rfl p c hd hs p₀ c₀ hd₀ hs₀
      fun U ↦ by rw [← hf₀, ← hf]

private noncomputable def toSubSpanLinearMap {B : BooleanSubalgebra α} (μ : Charge B) :
    subSpan B →ₗ[ℝ] ℝ := by
  classical
  let val : subSpan B → ℝ := fun f ↦ Classical.choose (toSubSpan_exists_val μ f)
  have hval_spec : ∀ (f : subSpan B) (n : ℕ) (p : Fin n → B) (c : Fin n → ℝ),
      Pairwise (Function.onFun Disjoint p) → Finset.univ.sup p = ⊤ →
      f.1 = ∑ i : Fin n, c i • stoneInd (p i : α) →
      val f = ∑ i : Fin n, c i * μ (p i) := fun f ↦ Classical.choose_spec (toSubSpan_exists_val μ f)
  have hval_add : ∀ f g : subSpan B, val (f + g) = val f + val g := by
    intro f g
    obtain ⟨n, p, c, hp_d, hp_s, hf⟩ := exists_partition_repr f.2
    obtain ⟨m, q, d, hq_d, hq_s, hg⟩ := exists_partition_repr g.2
    let e : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
    let r : Fin (n * m) → B := fun k ↦ p (e k).1 ⊓ q (e k).2
    have hr_d : Pairwise (Function.onFun Disjoint r) := fun k₁ k₂ hne ↦ by
      have hne' : e k₁ ≠ e k₂ := fun h ↦ hne (e.injective h)
      by_cases h1 : (e k₁).1 = (e k₂).1
      · exact (hq_d fun h2 ↦ hne' (Prod.ext h1 h2)).mono inf_le_right inf_le_right
      · exact (hp_d h1).mono inf_le_left inf_le_left
    have hp_decomp : ∀ i : Fin n, p i = Finset.univ.sup fun j : Fin m ↦ p i ⊓ q j := fun i ↦ by
      rw [← Finset.sup_inf_distrib_left, hq_s, inf_top_eq]
    have hq_decomp : ∀ j : Fin m, q j = Finset.univ.sup fun i : Fin n ↦ p i ⊓ q j := fun j ↦ by
      rw [← Finset.sup_inf_distrib_right, hp_s, top_inf_eq]
    have hr_s : Finset.univ.sup r = ⊤ := by
      refine le_antisymm _root_.le_top ?_; rw [← hp_s]
      refine Finset.sup_le fun i _ ↦ ?_; rw [hp_decomp i]
      exact Finset.sup_le fun j _ ↦
        (show r (e.symm (i, j)) = p i ⊓ q j by simp only [r, Equiv.apply_symm_apply]) ▸
          Finset.le_sup (f := r) (Finset.mem_univ _)
    have hind_p : ∀ i : Fin n, stoneInd (p i : α) =
        ∑ j : Fin m, stoneInd ((p i ⊓ q j : B) : α) := fun i ↦ by
      rw [show (p i : α) = Finset.univ.sup (fun j : Fin m ↦ ((p i ⊓ q j : B) : α)) by
        rw [← coe_finset_sup_subalgebra, ← hp_decomp i]]
      refine stoneInd_finset_sup_disjoint _ _ fun j₁ _ j₂ _ hne ↦ ?_
      change Disjoint (B.subtype (p i ⊓ q j₁)) (B.subtype (p i ⊓ q j₂))
      rw [disjoint_iff, ← map_inf B.subtype,
        disjoint_iff.mp ((hq_d hne).mono inf_le_right inf_le_right), BotHomClass.map_bot]
    have hind_q : ∀ j : Fin m, stoneInd (q j : α) =
        ∑ i : Fin n, stoneInd ((p i ⊓ q j : B) : α) := fun j ↦ by
      rw [show (q j : α) = Finset.univ.sup (fun i : Fin n ↦ ((p i ⊓ q j : B) : α)) by
        rw [← coe_finset_sup_subalgebra, ← hq_decomp j]]
      refine stoneInd_finset_sup_disjoint _ _ fun i₁ _ i₂ _ hne ↦ ?_
      change Disjoint (B.subtype (p i₁ ⊓ q j)) (B.subtype (p i₂ ⊓ q j))
      rw [disjoint_iff, ← map_inf B.subtype,
        disjoint_iff.mp ((hp_d hne).mono inf_le_left inf_le_left), BotHomClass.map_bot]
    have hμ_p : ∀ i : Fin n, μ (p i) = ∑ j : Fin m, μ (p i ⊓ q j) := fun i ↦ by
      conv_lhs => rw [hp_decomp i]
      exact μ.map_finset_sup_disjoint _ _ fun j₁ _ j₂ _ hne ↦
        (hq_d hne).mono inf_le_right inf_le_right
    have hμ_q : ∀ j : Fin m, μ (q j) = ∑ i : Fin n, μ (p i ⊓ q j) := fun j ↦ by
      conv_lhs => rw [hq_decomp j]
      exact μ.map_finset_sup_disjoint _ _ fun i₁ _ i₂ _ hne ↦
        (hp_d hne).mono inf_le_left inf_le_left
    have hfg : (f + g).1 = ∑ k : Fin (n * m), (c (e k).1 + d (e k).2) • stoneInd (r k : α) := by
      change f.1 + g.1 = _
      rw [hf, hg]; simp_rw [hind_p, hind_q, Finset.smul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i ↦ d j • stoneInd ((p i ⊓ q j : B) : α)), ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, ← add_smul]
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp e (fun ij : Fin n × Fin m ↦
        (c ij.1 + d ij.2) • stoneInd ((p ij.1 ⊓ q ij.2 : B) : α))).symm
    rw [hval_spec (f + g) (n * m) r (fun k ↦ c (e k).1 + d (e k).2) hr_d hr_s hfg,
      hval_spec f n p c hp_d hp_s hf, hval_spec g m q d hq_d hq_s hg]
    calc ∑ k : Fin (n * m), (c (e k).1 + d (e k).2) * μ (r k)
        = ∑ ij : Fin n × Fin m, (c ij.1 + d ij.2) * μ (p ij.1 ⊓ q ij.2) :=
          Equiv.sum_comp e (fun ij : Fin n × Fin m ↦ (c ij.1 + d ij.2) * μ (p ij.1 ⊓ q ij.2))
      _ = (∑ i : Fin n, ∑ j : Fin m, c i * μ (p i ⊓ q j)) +
            (∑ j : Fin m, ∑ i : Fin n, d j * μ (p i ⊓ q j)) := by
          rw [Fintype.sum_prod_type]; simp_rw [add_mul, Finset.sum_add_distrib]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun i j ↦ d j * μ (p i ⊓ q j))]
      _ = (∑ i : Fin n, c i * μ (p i)) + ∑ j : Fin m, d j * μ (q j) := by
          simp_rw [← Finset.mul_sum, ← hμ_p, ← hμ_q]
  have hval_smul : ∀ (r : ℝ) (f : subSpan B), val (r • f) = r * val f := by
    intro r f
    obtain ⟨n, p, c, hp_d, hp_s, hf⟩ := exists_partition_repr f.2
    have hrf : (r • f).1 = ∑ i : Fin n, (r * c i) • stoneInd (p i : α) := by
      change r • f.1 = _; rw [hf, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul]
    rw [hval_spec (r • f) n p (fun i ↦ r * c i) hp_d hp_s hrf,
      hval_spec f n p c hp_d hp_s hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact { toFun := val, map_add' := hval_add, map_smul' := hval_smul }

private lemma sup_fin2_compl {γ : Type*} [BooleanAlgebra γ] (b : γ) :
    (Finset.univ : Finset (Fin 2)).sup ![b, bᶜ] = ⊤ := by
  refine le_antisymm _root_.le_top ?_
  calc (⊤ : γ) = b ⊔ bᶜ := sup_compl_eq_top.symm
    _ = (![b, bᶜ] : Fin 2 → γ) 0 ⊔ (![b, bᶜ] : Fin 2 → γ) 1 := rfl
    _ ≤ Finset.univ.sup ![b, bᶜ] :=
      sup_le (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))

private lemma toSubSpanLinearMap_apply_ind {B : BooleanSubalgebra α} (μ : Charge B) (b : B) :
    toSubSpanLinearMap μ ⟨stoneInd (b : α), stoneInd_mem_subSpan b⟩ = μ b := by
  classical
  change Classical.choose (toSubSpan_exists_val μ _) = μ b
  let p : Fin 2 → B := ![b, bᶜ]
  let c : Fin 2 → ℝ := ![1, 0]
  have hd : Pairwise (Function.onFun Disjoint p) := fun i j hne ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hne
  have hrepr : stoneInd (b : α) = ∑ i : Fin 2, c i • stoneInd (p i : α) := by
    rw [Fin.sum_univ_two]; simp [p, c]
  rw [Classical.choose_spec (toSubSpan_exists_val μ _) 2 p c hd (sup_fin2_compl b) hrepr,
    Fin.sum_univ_two]
  simp [p, c]

private lemma toSubSpanLinearMap_le_of_le {A B : BooleanSubalgebra α}
    (μ₁ : Charge A) (μ₂ : Charge B)
    (hle : ∀ (a : A) (b : B), (a : α) ≤ (b : α) → μ₁ a ≤ μ₂ b) (htop : μ₁ ⊤ = μ₂ ⊤)
    (f : subSpan A) (g : subSpan B) (hfg : ∀ U : StoneSpectrum α, f.1 U ≤ g.1 U) :
    toSubSpanLinearMap μ₁ f ≤ toSubSpanLinearMap μ₂ g := by
  obtain ⟨n, p, c, hp_d, hp_s, hf⟩ := exists_partition_repr f.2
  obtain ⟨m, q, d, hq_d, hq_s, hg⟩ := exists_partition_repr g.2
  have h1 : toSubSpanLinearMap μ₁ f = ∑ i : Fin n, c i * μ₁ (p i) := by
    have hlin : f = ∑ i : Fin n, c i • ⟨stoneInd (p i : α), stoneInd_mem_subSpan (p i)⟩ := by
      ext U; simp [hf]
    rw [hlin, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, toSubSpanLinearMap_apply_ind]
  have h2 : toSubSpanLinearMap μ₂ g = ∑ j : Fin m, d j * μ₂ (q j) := by
    have hlin : g = ∑ j : Fin m, d j • ⟨stoneInd (q j : α), stoneInd_mem_subSpan (q j)⟩ := by
      ext U; simp [hg]
    rw [hlin, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, toSubSpanLinearMap_apply_ind]
  rw [h1, h2]
  exact partition_sum_le_of_le μ₁ μ₂ hle htop p c hp_d hp_s q d hq_d hq_s
    fun U ↦ by rw [← hf, ← hg]; exact hfg U

private lemma exists_le_const_of_mem_subSpan_top {f : StoneSpectrum α → ℝ}
    (hf : f ∈ subSpan (⊤ : BooleanSubalgebra α)) :
    ∃ M : ℝ, ∀ U : StoneSpectrum α, f U ≤ M := by
  classical
  obtain ⟨n, p, c, _, _, hrepr⟩ := exists_partition_repr hf
  refine ⟨∑ i : Fin n, |c i|, fun U ↦ ?_⟩
  rw [hrepr, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, stoneInd]
  split_ifs
  · simpa using le_abs_self (c i)
  · simp [abs_nonneg]

/-- **Common Extension Theorem (Bhaskara Rao–Bhaskara Rao Theorem 3.6.1)**:
Given Boolean subalgebras `A, B : BooleanSubalgebra α` and charges `μ₁ : Charge A`,
`μ₂ : Charge B`, there exists a common extension `ν : Charge α` with `ν.restrict A = μ₁` and
`ν.restrict B = μ₂` if and only if for all `a ∈ A` and `b ∈ B`,
`(a : α) ≤ b → μ₁ a ≤ μ₂ b` and `(b : α) ≤ a → μ₂ b ≤ μ₁ a`. -/
theorem exists_common_extension_iff {A B : BooleanSubalgebra α}
    (μ₁ : Charge A) (μ₂ : Charge B) :
    (∃ ν : Charge α, ν.restrict A = μ₁ ∧ ν.restrict B = μ₂) ↔
      (∀ (a : A) (b : B), (a : α) ≤ (b : α) → μ₁ a ≤ μ₂ b) ∧
      (∀ (a : A) (b : B), (b : α) ≤ (a : α) → μ₂ b ≤ μ₁ a) := by
  constructor
  · rintro ⟨ν, rfl, rfl⟩
    exact ⟨fun a b hab ↦ ν.mono hab, fun a b hba ↦ ν.mono hba⟩
  · rintro ⟨hAB, hBA⟩
    have htop : μ₁ ⊤ = μ₂ ⊤ := le_antisymm (hAB ⊤ ⊤ le_rfl) (hBA ⊤ ⊤ le_rfl)
    let L₁ : subSpan A →ₗ[ℝ] ℝ := toSubSpanLinearMap μ₁
    let L₂ : subSpan B →ₗ[ℝ] ℝ := toSubSpanLinearMap μ₂
    let E := subSpan (⊤ : BooleanSubalgebra α)
    have hA_le : subSpan A ≤ subSpan (⊤ : BooleanSubalgebra α) := by
      rw [subSpan, Submodule.span_le]; rintro _ ⟨a, rfl⟩
      exact stoneInd_mem_subSpan (B := ⊤) ⟨a.1, trivial⟩
    have hB_le : subSpan B ≤ subSpan (⊤ : BooleanSubalgebra α) := by
      rw [subSpan, Submodule.span_le]; rintro _ ⟨b, rfl⟩
      exact stoneInd_mem_subSpan (B := ⊤) ⟨b.1, trivial⟩
    let P_amb : Submodule ℝ (StoneSpectrum α → ℝ) := subSpan A ⊔ subSpan B
    have hP_le : P_amb ≤ subSpan (⊤ : BooleanSubalgebra α) := sup_le hA_le hB_le
    have hL_mono : ∀ (f : subSpan A) (g : subSpan B),
        (∀ U : StoneSpectrum α, 0 ≤ f.1 U + g.1 U) → 0 ≤ L₁ f + L₂ g := fun f g hfg ↦ by
      have hle := toSubSpanLinearMap_le_of_le μ₁ μ₂ hAB htop (-f) g fun U ↦ by
        change -f.1 U ≤ g.1 U; linarith [hfg U]
      rw [map_neg] at hle; linarith
    have hL_well : ∀ (f₁ f₂ : subSpan A) (g₁ g₂ : subSpan B),
        f₁.1 + g₁.1 = f₂.1 + g₂.1 → L₁ f₁ + L₂ g₁ = L₁ f₂ + L₂ g₂ := fun f₁ f₂ g₁ g₂ heq ↦ by
      have hm1 := hL_mono (f₁ - f₂) (g₁ - g₂) fun U ↦ by
        have h := congrFun heq U; simp only [Pi.add_apply] at h
        change 0 ≤ (f₁.1 U - f₂.1 U) + (g₁.1 U - g₂.1 U); linarith
      have hm2 := hL_mono (f₂ - f₁) (g₂ - g₁) fun U ↦ by
        have h := congrFun heq U; simp only [Pi.add_apply] at h
        change 0 ≤ (f₂.1 U - f₁.1 U) + (g₂.1 U - g₁.1 U); linarith
      rw [map_sub, map_sub] at hm1 hm2; linarith
    let P : Submodule ℝ E := P_amb.comap (Submodule.subtype (subSpan (⊤ : BooleanSubalgebra α)))
    have hmem_P : ∀ u : P, ∃ (f : subSpan A) (g : subSpan B), u.1.1 = f.1 + g.1 := fun u ↦ by
      obtain ⟨f, hf, g, hg, heq⟩ := Submodule.mem_sup.mp u.2
      exact ⟨⟨f, hf⟩, ⟨g, hg⟩, heq.symm⟩
    let Lval : P → ℝ := fun u ↦
      L₁ (Classical.choose (hmem_P u)) + L₂ (Classical.choose (Classical.choose_spec (hmem_P u)))
    have hLval_eq : ∀ (u : P) (f : subSpan A) (g : subSpan B),
        u.1.1 = f.1 + g.1 → Lval u = L₁ f + L₂ g := fun u f g heq ↦
      hL_well _ f _ g ((Classical.choose_spec (Classical.choose_spec (hmem_P u))).symm.trans heq)
    let L_P : E →ₗ.[ℝ] ℝ :=
      { domain := P
        toFun :=
          { toFun := Lval
            map_add' := fun u v ↦ by
              obtain ⟨f₁, g₁, h₁⟩ := hmem_P u; obtain ⟨f₂, g₂, h₂⟩ := hmem_P v
              have huv : (u + v).1.1 = (f₁ + f₂).1 + (g₁ + g₂).1 := by
                change u.1.1 + v.1.1 = (f₁.1 + f₂.1) + (g₁.1 + g₂.1); rw [h₁, h₂]; abel
              rw [hLval_eq (u + v) (f₁ + f₂) (g₁ + g₂) huv, hLval_eq u f₁ g₁ h₁,
                hLval_eq v f₂ g₂ h₂, map_add, map_add]; ring
            map_smul' := fun r u ↦ by
              obtain ⟨f, g, hfg⟩ := hmem_P u
              have hru : (r • u).1.1 = (r • f).1 + (r • g).1 := by
                change r • u.1.1 = r • f.1 + r • g.1; rw [hfg, smul_add]
              rw [hLval_eq (r • u) (r • f) (r • g) hru, hLval_eq u f g hfg,
                map_smul, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
              ring } }
    let s : PointedCone ℝ E :=
      { carrier := {x : E | ∀ U : StoneSpectrum α, 0 ≤ x.1 U}
        zero_mem' := fun _ ↦ le_refl 0
        add_mem' := fun hx hy U ↦ add_nonneg (hx U) (hy U)
        smul_mem' := fun c _ hx U ↦ mul_nonneg c.2 (hx U) }
    have hnonneg : ∀ x : L_P.domain, (x : E) ∈ s → 0 ≤ L_P x := fun x hx ↦ by
      obtain ⟨f, g, hfg⟩ := hmem_P x
      change 0 ≤ Lval x; rw [hLval_eq x f g hfg]
      exact hL_mono f g fun U ↦ by
        have hU := congrFun hfg U; simp only [Pi.add_apply] at hU; rw [← hU]; exact hx U
    have hdense : ∀ y : E, ∃ x : L_P.domain, (x : E) + y ∈ s := fun y ↦ by
      obtain ⟨M, hM⟩ := exists_le_const_of_mem_subSpan_top (-y).2
      have hM_mem : M • stoneInd (⊤ : α) ∈ P_amb :=
        Submodule.mem_sup_left (Submodule.smul_mem _ M (stoneInd_mem_subSpan (B := A) ⊤))
      refine ⟨⟨⟨M • stoneInd (⊤ : α), hP_le hM_mem⟩, hM_mem⟩, fun U ↦ ?_⟩
      have hU := hM U; change -y.1 U ≤ M at hU
      change 0 ≤ M * stoneInd (⊤ : α) U + y.1 U; rw [stoneInd_top]; linarith
    obtain ⟨G, hG_ext, hG_nonneg⟩ := riesz_extension s L_P hnonneg hdense
    let mkE : α → E := fun c ↦ ⟨stoneInd c, stoneInd_mem_subSpan (B := ⊤) ⟨c, trivial⟩⟩
    refine ⟨{
      toFun := fun c ↦ G (mkE c)
      map_bot' := by rw [show mkE ⊥ = 0 from Subtype.ext stoneInd_bot, map_zero]
      nonneg' := fun c ↦ hG_nonneg (mkE c) fun U ↦ by
        classical simp [mkE, stoneInd]; split_ifs <;> norm_num
      map_sup_disjoint' := fun c₁ c₂ h ↦ by
        rw [show mkE (c₁ ⊔ c₂) = mkE c₁ + mkE c₂ from Subtype.ext (stoneInd_sup_disjoint h),
          map_add]
    }, ?_, ?_⟩
    · ext a
      have ha_P : mkE (a : α) ∈ P := Submodule.mem_sup_left (stoneInd_mem_subSpan a)
      change G (mkE (a : α)) = μ₁ a
      rw [hG_ext ⟨mkE (a : α), ha_P⟩]
      change Lval ⟨mkE (a : α), ha_P⟩ = μ₁ a
      rw [hLval_eq _ ⟨stoneInd (a : α), stoneInd_mem_subSpan a⟩ 0 (by simp [mkE]), map_zero,
        add_zero, toSubSpanLinearMap_apply_ind]
    · ext b
      have hb_P : mkE (b : α) ∈ P := Submodule.mem_sup_right (stoneInd_mem_subSpan b)
      change G (mkE (b : α)) = μ₂ b
      rw [hG_ext ⟨mkE (b : α), hb_P⟩]
      change Lval ⟨mkE (b : α), hb_P⟩ = μ₂ b
      rw [hLval_eq _ 0 ⟨stoneInd (b : α), stoneInd_mem_subSpan b⟩ (by simp [mkE]), map_zero,
        zero_add, toSubSpanLinearMap_apply_ind]

/-- **Common Extension Corollary for Probability Charges**: if `μ₁ : Charge A` and `μ₂ : Charge B`
are probability charges satisfying `(a : α) ≤ b → μ₁ a ≤ μ₂ b` for all `a ∈ A`, `b ∈ B`, then they
admit a common probability charge extension `ν : Charge α`. -/
theorem exists_common_prob_extension_of_le {A B : BooleanSubalgebra α}
    (μ₁ : Charge A) (μ₂ : Charge B) (hμ₁ : μ₁.IsProb) (hμ₂ : μ₂.IsProb)
    (hle : ∀ (a : A) (b : B), (a : α) ≤ (b : α) → μ₁ a ≤ μ₂ b) :
    ∃ ν : Charge α, ν.IsProb ∧ ν.restrict A = μ₁ ∧ ν.restrict B = μ₂ := by
  have hrev : ∀ (a : A) (b : B), (b : α) ≤ (a : α) → μ₂ b ≤ μ₁ a := fun a b hba ↦ by
    have h1 := hle aᶜ bᶜ (compl_le_compl hba)
    rw [hμ₁.map_compl, hμ₂.map_compl] at h1; linarith
  obtain ⟨ν, hνA, hνB⟩ := (exists_common_extension_iff μ₁ μ₂).mpr ⟨hle, hrev⟩
  refine ⟨ν, ?_, hνA, hνB⟩
  rw [isProb_iff]
  have htop : ν.restrict A ⊤ = μ₁ ⊤ := by rw [hνA]
  rw [restrict_apply] at htop
  exact htop.trans hμ₁

/-- Inner charge bound `sup {μ b | b ∈ B, b ≤ x}` for a charge `μ` on a subalgebra `B`. -/
noncomputable def innerBound (B : BooleanSubalgebra α) (μ : Charge B) (x : α) : ℝ :=
  sSup ((fun b : B ↦ μ b) '' {b : B | (b : α) ≤ x})

/-- Definitional equality for `Charge.innerBound`. -/
theorem innerBound_def (B : BooleanSubalgebra α) (μ : Charge B) (x : α) :
    innerBound B μ x = sSup ((fun b : B ↦ μ b) '' {b : B | (b : α) ≤ x}) := rfl

/-- Outer charge bound `inf {μ b | b ∈ B, x ≤ b}` for a charge `μ` on a subalgebra `B`. -/
noncomputable def outerBound (B : BooleanSubalgebra α) (μ : Charge B) (x : α) : ℝ :=
  sInf ((fun b : B ↦ μ b) '' {b : B | x ≤ (b : α)})

/-- Definitional equality for `Charge.outerBound`. -/
theorem outerBound_def (B : BooleanSubalgebra α) (μ : Charge B) (x : α) :
    outerBound B μ x = sInf ((fun b : B ↦ μ b) '' {b : B | x ≤ (b : α)}) := rfl

/-- Every lower approximant `b ∈ B` with `b ≤ x` satisfies `μ b ≤ innerBound B μ x`. -/
theorem le_innerBound {B : BooleanSubalgebra α} (μ : Charge B) (x : α) {b : B}
    (hb : (b : α) ≤ x) : μ b ≤ innerBound B μ x := by
  refine le_csSup ⟨μ ⊤, ?_⟩ ⟨b, hb, rfl⟩
  rintro _ ⟨b', -, rfl⟩; exact μ.le_top b'

/-- Every upper approximant `b ∈ B` with `x ≤ b` satisfies `outerBound B μ x ≤ μ b`. -/
theorem outerBound_le {B : BooleanSubalgebra α} (μ : Charge B) (x : α) {b : B}
    (hb : x ≤ (b : α)) : outerBound B μ x ≤ μ b := by
  refine csInf_le ⟨0, ?_⟩ ⟨b, hb, rfl⟩
  rintro _ ⟨b', -, rfl⟩; exact μ.apply_nonneg b'

/-- The inner bound never exceeds the outer bound: `innerBound B μ x ≤ outerBound B μ x`. -/
theorem innerBound_le_outerBound (B : BooleanSubalgebra α) (μ : Charge B) (x : α) :
    innerBound B μ x ≤ outerBound B μ x := by
  refine csSup_le ⟨0, ⟨⊥, _root_.bot_le, μ.map_bot⟩⟩ ?_
  rintro _ ⟨b₁, hb₁, rfl⟩
  refine le_csInf ⟨μ ⊤, ⟨⊤, _root_.le_top, rfl⟩⟩ ?_
  rintro _ ⟨b₂, hb₂, rfl⟩; exact μ.mono (hb₁.trans hb₂)

/-- **One-Step Value-Prescribing Extension Theorem (Bhaskara Rao–Bhaskara Rao Theorem 3.3.3)**:
for any Boolean subalgebra `B : BooleanSubalgebra α`, charge `μ : Charge B`, element `x : α`,
and real number `d ∈ [innerBound B μ x, outerBound B μ x]`, there exists a charge `ν : Charge α`
extending `μ` with `ν x = d`. -/
theorem exists_extension_eq_at (B : BooleanSubalgebra α) (μ : Charge B) (x : α)
    {d : ℝ} (hd₁ : innerBound B μ x ≤ d) (hd₂ : d ≤ outerBound B μ x) :
    ∃ ν : Charge α, ν.restrict B = μ ∧ ν x = d := by
  have hd_nonneg : 0 ≤ d := by
    have h0 := (le_innerBound μ x (b := ⊥) _root_.bot_le).trans hd₁; simpa using h0
  have hd_le_top : d ≤ μ ⊤ := hd₂.trans (outerBound_le μ x (b := ⊤) _root_.le_top)
  let C : BooleanSubalgebra α := BooleanSubalgebra.adjoin ⊥ x
  have hmemC : ∀ c : C, (c : α) = ⊥ ∨ (c : α) = x ∨ (c : α) = xᶜ ∨ (c : α) = ⊤ := fun c ↦ by
    obtain ⟨m₁, hm₁, m₂, hm₂, heq⟩ := (BooleanSubalgebra.mem_adjoin_iff (M := ⊥) (x := x)).mp c.2
    rw [BooleanSubalgebra.mem_bot] at hm₁ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · left; simpa using heq
    · right; right; left; simpa using heq
    · right; left; simpa using heq
    · right; right; right; simpa [sup_compl_eq_top] using heq
  by_cases hx_bot : x = ⊥
  · have hd0 : d = 0 := by
      have hle : d ≤ 0 := hd₂.trans (by
        have := outerBound_le μ x (b := ⊥) (by rw [hx_bot]; exact le_rfl); simpa using this)
      linarith
    obtain ⟨ν, hνB, -⟩ := (exists_common_extension_iff μ μ).mpr
      ⟨fun _ _ h ↦ μ.mono h, fun _ _ h ↦ μ.mono h⟩
    exact ⟨ν, hνB, by rw [hx_bot, ν.map_bot, hd0]⟩
  · by_cases hx_top : x = ⊤
    · have hdtop : d = μ ⊤ := by
        have hge : μ ⊤ ≤ d :=
          (le_innerBound μ x (b := ⊤) (by rw [hx_top]; exact le_rfl)).trans hd₁
        linarith
      obtain ⟨ν, hνB, -⟩ := (exists_common_extension_iff μ μ).mpr
        ⟨fun _ _ h ↦ μ.mono h, fun _ _ h ↦ μ.mono h⟩
      refine ⟨ν, hνB, ?_⟩
      have htop : ν.restrict B ⊤ = μ ⊤ := by rw [hνB]
      rw [restrict_apply] at htop; rw [hx_top, hdtop]; exact htop
    · have hx_ne_compl : x ≠ xᶜ := fun h ↦ by
        have h1 : x ⊓ x = x ⊓ xᶜ := congrArg (x ⊓ ·) h
        rw [inf_idem, inf_compl_eq_bot] at h1; exact hx_bot h1
      have hcompl_ne_bot : xᶜ ≠ ⊥ := fun h ↦ hx_top (compl_eq_bot.mp h)
      have hcompl_ne_top : xᶜ ≠ ⊤ := fun h ↦ hx_bot (compl_eq_top.mp h)
      have hbot_ne_top : (⊥ : α) ≠ ⊤ := fun h ↦
        hx_bot (le_antisymm (_root_.le_top.trans_eq h.symm) _root_.bot_le)
      let fC : C → ℝ := fun c ↦ by
        classical exact
          if (c : α) = ⊥ then 0 else if (c : α) = x then d
          else if (c : α) = xᶜ then μ ⊤ - d else μ ⊤
      have hfC_bot : ∀ c : C, (c : α) = ⊥ → fC c = 0 := fun c hc ↦ by
        classical dsimp only [fC]; rw [ite_eq_left hc]
      have hfC_x : ∀ c : C, (c : α) = x → fC c = d := fun c hc ↦ by
        classical dsimp only [fC]; rw [ite_eq_right (hc.symm ▸ hx_bot), ite_eq_left hc]
      have hfC_xc : ∀ c : C, (c : α) = xᶜ → fC c = μ ⊤ - d := fun c hc ↦ by
        classical dsimp only [fC]
        rw [ite_eq_right (hc.symm ▸ hcompl_ne_bot), ite_eq_right (hc.symm ▸ hx_ne_compl.symm),
          ite_eq_left hc]
      have hfC_top : ∀ c : C, (c : α) = ⊤ → fC c = μ ⊤ := fun c hc ↦ by
        classical dsimp only [fC]
        rw [ite_eq_right (hc.symm ▸ hbot_ne_top.symm), ite_eq_right (hc.symm ▸ Ne.symm hx_top),
          ite_eq_right (hc.symm ▸ Ne.symm hcompl_ne_top)]
      let μ₂ : Charge C :=
        { toFun := fC
          map_bot' := hfC_bot ⊥ rfl
          nonneg' := fun c ↦ by
            rcases hmemC c with h | h | h | h
            · rw [hfC_bot c h]
            · rw [hfC_x c h]; exact hd_nonneg
            · rw [hfC_xc c h]; linarith
            · rw [hfC_top c h]; exact μ.apply_nonneg ⊤
          map_sup_disjoint' := fun c₁ c₂ hdisj ↦ by
            have hdisj_coe : Disjoint (c₁ : α) (c₂ : α) := by
              rw [disjoint_iff] at hdisj ⊢
              exact (map_inf C.subtype c₁ c₂).symm.trans (by rw [hdisj, BotHomClass.map_bot])
            have hsup_coe : ((c₁ ⊔ c₂ : C) : α) = (c₁ : α) ⊔ (c₂ : α) := rfl
            rcases hmemC c₁ with h₁ | h₁ | h₁ | h₁ <;> rcases hmemC c₂ with h₂ | h₂ | h₂ | h₂
            · rw [hfC_bot _ (by rw [hsup_coe, h₁, h₂, bot_sup_eq]), hfC_bot _ h₁, hfC_bot _ h₂,
                add_zero]
            · rw [hfC_x _ (by rw [hsup_coe, h₁, h₂, bot_sup_eq]), hfC_bot _ h₁, hfC_x _ h₂,
                zero_add]
            · rw [hfC_xc _ (by rw [hsup_coe, h₁, h₂, bot_sup_eq]), hfC_bot _ h₁, hfC_xc _ h₂,
                zero_add]
            · rw [hfC_top _ (by rw [hsup_coe, h₁, h₂, bot_sup_eq]), hfC_bot _ h₁, hfC_top _ h₂,
                zero_add]
            · rw [hfC_x _ (by rw [hsup_coe, h₁, h₂, sup_bot_eq]), hfC_x _ h₁, hfC_bot _ h₂,
                add_zero]
            · rw [h₁, h₂] at hdisj_coe; exact absurd (disjoint_self.mp hdisj_coe) hx_bot
            · rw [hfC_top _ (by rw [hsup_coe, h₁, h₂, sup_compl_eq_top]), hfC_x _ h₁, hfC_xc _ h₂]
              ring
            · rw [h₁, h₂] at hdisj_coe; exact absurd (disjoint_top.mp hdisj_coe) hx_bot
            · rw [hfC_xc _ (by rw [hsup_coe, h₁, h₂, sup_bot_eq]), hfC_xc _ h₁, hfC_bot _ h₂,
                add_zero]
            · rw [hfC_top _ (by rw [hsup_coe, h₁, h₂, compl_sup_eq_top]), hfC_xc _ h₁, hfC_x _ h₂]
              ring
            · rw [h₁, h₂] at hdisj_coe; exact absurd (disjoint_self.mp hdisj_coe) hcompl_ne_bot
            · rw [h₁, h₂] at hdisj_coe; exact absurd (disjoint_top.mp hdisj_coe) hcompl_ne_bot
            · rw [hfC_top _ (by rw [hsup_coe, h₁, h₂, sup_bot_eq]), hfC_top _ h₁, hfC_bot _ h₂,
                add_zero]
            · rw [h₁, h₂] at hdisj_coe; exact absurd (top_disjoint.mp hdisj_coe) hx_bot
            · rw [h₁, h₂] at hdisj_coe; exact absurd (top_disjoint.mp hdisj_coe) hcompl_ne_bot
            · rw [h₁, h₂] at hdisj_coe; exact absurd (disjoint_self.mp hdisj_coe) hbot_ne_top.symm }
      have hBC : ∀ (b : B) (c : C), (b : α) ≤ (c : α) → μ b ≤ μ₂ c := fun b c hbc ↦ by
        rcases hmemC c with h | h | h | h
        · rw [h, le_bot_iff] at hbc
          rw [show b = ⊥ from Subtype.ext hbc, μ.map_bot]; exact μ₂.apply_nonneg c
        · change μ b ≤ fC c; rw [hfC_x c h]; exact (le_innerBound μ x (h ▸ hbc)).trans hd₁
        · change μ b ≤ fC c; rw [hfC_xc c h]
          have hxb : x ≤ ((bᶜ : B) : α) := le_compl_iff_le_compl.mp (h ▸ hbc)
          have h1 := hd₂.trans (outerBound_le μ x hxb)
          rw [μ.map_compl] at h1; linarith
        · change μ b ≤ fC c; rw [hfC_top c h]; exact μ.le_top b
      have hCB : ∀ (b : B) (c : C), (c : α) ≤ (b : α) → μ₂ c ≤ μ b := fun b c hcb ↦ by
        rcases hmemC c with h | h | h | h
        · change fC c ≤ μ b; rw [hfC_bot c h]; exact μ.apply_nonneg b
        · change fC c ≤ μ b; rw [hfC_x c h]; exact hd₂.trans (outerBound_le μ x (h ▸ hcb))
        · change fC c ≤ μ b; rw [hfC_xc c h]
          have hbx : ((bᶜ : B) : α) ≤ x := compl_le_iff_compl_le.mp (h ▸ hcb)
          have h1 := (le_innerBound μ x hbx).trans hd₁
          rw [μ.map_compl] at h1; linarith
        · change fC c ≤ μ b; rw [hfC_top c h]
          rw [show b = ⊤ from Subtype.ext (top_le_iff.mp (h ▸ hcb))]
      obtain ⟨ν, hνB, hνC⟩ := (exists_common_extension_iff μ μ₂).mpr ⟨hBC, hCB⟩
      have hxC : x ∈ C := BooleanSubalgebra.mem_adjoin_self ⊥ x
      refine ⟨ν, hνB, ?_⟩
      have hx_eq : ν.restrict C ⟨x, hxC⟩ = μ₂ ⟨x, hxC⟩ := by rw [hνC]
      rw [restrict_apply] at hx_eq
      exact hx_eq.trans (hfC_x ⟨x, hxC⟩ rfl)

/-- Every charge `μ` on a Boolean subalgebra `B : BooleanSubalgebra α` extends to a charge on `α`.
-/
theorem exists_extension (B : BooleanSubalgebra α) (μ : Charge B) :
    ∃ ν : Charge α, ν.restrict B = μ := by
  obtain ⟨ν, hνB, -⟩ := (exists_common_extension_iff μ μ).mpr
    ⟨fun _ _ h ↦ μ.mono h, fun _ _ h ↦ μ.mono h⟩
  exact ⟨ν, hνB⟩

end Extensions

/-! ### 3. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Point-mass charge on `Set (Fin 2)` at `i₀ : Fin 2`. -/
noncomputable def pointFinTwoCharge (i₀ : Fin 2) : Charge (Set (Fin 2)) where
  toFun s := by classical exact if i₀ ∈ s then 1 else 0
  map_bot' := by classical simp
  nonneg' _ := by classical split_ifs <;> norm_num
  map_sup_disjoint' s t h := by
    classical
    by_cases hs : i₀ ∈ s
    · have ht : i₀ ∉ t := fun ht ↦ Set.disjoint_left.mp h hs ht
      simp [hs, ht]
    · by_cases ht : i₀ ∈ t <;> simp [hs, ht]

/-- Evaluation of `pointFinTwoCharge i₀`. -/
@[simp, grind =]
theorem pointFinTwoCharge_apply (i₀ : Fin 2) (s : Set (Fin 2)) :
    pointFinTwoCharge i₀ s = by classical exact if i₀ ∈ s then 1 else 0 := rfl

/-- `pointFinTwoCharge i₀` is a probability charge on `Set (Fin 2)`. -/
theorem pointFinTwoCharge_isProb (i₀ : Fin 2) : (pointFinTwoCharge i₀).IsProb := by
  classical rw [isProb_iff, pointFinTwoCharge_apply]; simp

/-- Positive witness: uniform probability charge on `Set (Fin 2)` assigning mass `1 / 2` to each
singleton. -/
noncomputable def uniformFinTwoCharge : Charge (Set (Fin 2)) :=
  comb (1 / 2) (1 / 2) (by norm_num) (by norm_num) (pointFinTwoCharge 0) (pointFinTwoCharge 1)

/-- `uniformFinTwoCharge` is a probability charge on `Set (Fin 2)`. -/
theorem uniformFinTwoCharge_isProb : uniformFinTwoCharge.IsProb :=
  IsProb.comb (by norm_num) (by norm_num) (by norm_num)
    (pointFinTwoCharge_isProb 0) (pointFinTwoCharge_isProb 1)

/-- Negative sharpness witness: on `Set (Fin 2)`, two distinct Dirac probability charges on `⊤`
fail the mutual order condition and admit no common extension. -/
theorem exists_nontrivial_no_common_extension :
    ∃ (A B : BooleanSubalgebra (Set (Fin 2))) (μ₁ : Charge A) (μ₂ : Charge B),
      μ₁.IsProb ∧ μ₂.IsProb ∧ ¬ ∃ ν : Charge (Set (Fin 2)),
        ν.restrict A = μ₁ ∧ ν.restrict B = μ₂ := by
  refine ⟨⊤, ⊤, (pointFinTwoCharge 0).restrict ⊤, (pointFinTwoCharge 1).restrict ⊤,
    (pointFinTwoCharge_isProb 0).restrict ⊤, (pointFinTwoCharge_isProb 1).restrict ⊤, ?_⟩
  rintro ⟨ν, hν₀, hν₁⟩
  have h0 : ν ({0} : Set (Fin 2)) = 1 := by
    have h := congrArg (fun η : Charge (⊤ : BooleanSubalgebra (Set (Fin 2))) ↦
      η ⟨{0}, trivial⟩) hν₀
    rw [restrict_apply, restrict_apply, pointFinTwoCharge_apply] at h
    simpa using h
  have h1 : ν ({0} : Set (Fin 2)) = 0 := by
    have h := congrArg (fun η : Charge (⊤ : BooleanSubalgebra (Set (Fin 2))) ↦
      η ⟨{0}, trivial⟩) hν₁
    rw [restrict_apply, restrict_apply, pointFinTwoCharge_apply] at h
    simpa using h
  linarith

end Witnesses

end Charge

end BooleanAlgebra
