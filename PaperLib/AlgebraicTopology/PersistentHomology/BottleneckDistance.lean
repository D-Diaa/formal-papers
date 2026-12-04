module

public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalDecomposition
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Basic.PEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Bottleneck Distance, Upper Bound, and Gabriel Decomposition for Persistence Modules

This module develops the extended-interval bottleneck metric, proves the upper bound `d_I ≤ d_B`
for 1-parameter persistence modules, and establishes Gabriel $A_N$ interval decomposition for
finite-type 1-parameter persistence modules over arbitrary division rings:

1. **Extended-interval bottleneck distance**: `CategoryTheory.barDist`,
   `CategoryTheory.barDiagDist`, `CategoryTheory.BarcodeMatching`,
   `CategoryTheory.barcodeBottleneckDist`, pseudometric laws, and finiteness characterization.
2. **Upper bound (`d_I ≤ d_B`)**: explicit coproduct interleavings from partial matchings
   (`CategoryTheory.realInterleavingDist_directSum_IocTop_le_barcodeBottleneckDist`).
3. **Finite-type diagrams and Gabriel $A_N$ decomposition**: `CategoryTheory.IsFiniteTypeDiagram`,
   closure under interval modules and finite direct sums, and decomposition into `Set.IocTop`
   interval modules (`CategoryTheory.exists_iso_directSum_IocTop_of_isFiniteTypeDiagram`).

## Main declarations

- `CategoryTheory.barDist`, `CategoryTheory.barDiagDist`, `CategoryTheory.BarcodeMatching`,
  `CategoryTheory.barcodeBottleneckDist`: extended-interval bottleneck metric and matchings.
- `CategoryTheory.realInterleavingDist_directSum_IocTop_le_barcodeBottleneckDist`: bottleneck
  upper bound on the 1-parameter interleaving distance.
- `CategoryTheory.IsFiniteTypeDiagram`,
  `CategoryTheory.isFiniteTypeDiagram_intervalModule_IocTop`,
  `CategoryTheory.isFiniteTypeDiagram_directSum_IocTop`,
  `CategoryTheory.exists_iso_directSum_IocTop_of_isFiniteTypeDiagram`: stepwise-constant
  finite-dimensional persistence modules and Gabriel decomposition.
-/

@[expose] public section

namespace CategoryTheory

open Limits PaperLib.CategoryTheory
open scoped NNReal ENNReal ZeroObject

universe u w₁ w₂

section BottleneckDistance

/-! ### Extended-Interval Bottleneck Distance -/

/-- Extended $L^\infty$ distance on `ℝ × WithTop ℝ`: `max |a - c| |b - d|` on finite bars,
`|a - c|` on two `⊤` rays, and `⊤` otherwise. -/
noncomputable def barDist (p q : ℝ × WithTop ℝ) : ℝ≥0∞ := match p.2, q.2 with
  | (b : ℝ), (d : ℝ) => ENNReal.ofReal (max |p.1 - q.1| |b - d|)
  | ⊤, ⊤ => ENNReal.ofReal |p.1 - q.1| | _, _ => ⊤

/-- Definitional unfolding of `CategoryTheory.barDist`. -/
lemma barDist_def (p q : ℝ × WithTop ℝ) : barDist p q = match p.2, q.2 with
    | (b : ℝ), (d : ℝ) => ENNReal.ofReal (max |p.1 - q.1| |b - d|)
    | ⊤, ⊤ => ENNReal.ofReal |p.1 - q.1| | _, _ => ⊤ := rfl

/-- Evaluation of `CategoryTheory.barDist` on finite-endpoint pairs. -/
@[simp, grind =] lemma barDist_coe_coe (a b c d : ℝ) :
    barDist (a, (b : WithTop ℝ)) (c, (d : WithTop ℝ)) =
      ENNReal.ofReal (max |a - c| |b - d|) := rfl

/-- Evaluation of `CategoryTheory.barDist` on unbounded-ray pairs. -/
@[simp, grind =] lemma barDist_top_top (a c : ℝ) :
    barDist (a, ⊤) (c, ⊤) = ENNReal.ofReal |a - c| := rfl

/-- `CategoryTheory.barDist` between a finite bar and an unbounded ray equals `⊤`. -/
@[simp] lemma barDist_coe_top (a b c : ℝ) : barDist (a, (b : WithTop ℝ)) (c, ⊤) = ⊤ := rfl

/-- `CategoryTheory.barDist` between an unbounded ray and a finite bar equals `⊤`. -/
@[simp] lemma barDist_top_coe (a c d : ℝ) : barDist (a, ⊤) (c, (d : WithTop ℝ)) = ⊤ := rfl

/-- Reflexivity of `CategoryTheory.barDist`. -/
@[simp] theorem barDist_self (p : ℝ × WithTop ℝ) : barDist p p = 0 := by
  rcases p with ⟨a, b⟩; cases b <;> simp

/-- Symmetry of `CategoryTheory.barDist`. -/
theorem barDist_comm (p q : ℝ × WithTop ℝ) : barDist p q = barDist q p := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; cases b <;> cases d <;> simp [abs_sub_comm]

/-- Triangle inequality for `CategoryTheory.barDist`. -/
theorem barDist_triangle (p q r : ℝ × WithTop ℝ) : barDist p r ≤ barDist p q + barDist q r := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; rcases r with ⟨e, f⟩
  cases b <;> cases d <;> cases f <;> simp only [barDist_top_top, barDist_top_coe,
    barDist_coe_top, barDist_coe_coe, add_top, top_add, le_top]
  · exact (ENNReal.ofReal_le_ofReal (abs_sub_le a c e)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
  · rename_i b' d' f'
    exact (ENNReal.ofReal_le_ofReal (max_le
      ((abs_sub_le a c e).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_sub_le b' d' f').trans (add_le_add (le_max_right _ _) (le_max_right _ _))))).trans_eq
      (ENNReal.ofReal_add (le_max_of_le_left (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _)))

/-- Separation characterization of `CategoryTheory.barDist`: `barDist p q = 0` iff `p = q`. -/
theorem barDist_eq_zero_iff {p q : ℝ × WithTop ℝ} : barDist p q = 0 ↔ p = q := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases b <;> cases d <;> simp [sub_eq_zero, Prod.ext_iff]

/-- Finiteness characterization of `CategoryTheory.barDist`. -/
theorem barDist_lt_top_iff {p q : ℝ × WithTop ℝ} : barDist p q < ⊤ ↔ (p.2 = ⊤ ↔ q.2 = ⊤) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; cases b <;> cases d <;> simp

/-- Extended $L^\infty$ distance from `p : ℝ × WithTop ℝ` to the diagonal. -/
noncomputable def barDiagDist (p : ℝ × WithTop ℝ) : ℝ≥0∞ :=
  match p.2 with | (b : ℝ) => ENNReal.ofReal ((b - p.1) / 2) | ⊤ => ⊤

/-- Definitional unfolding of `CategoryTheory.barDiagDist`. -/
lemma barDiagDist_def (p : ℝ × WithTop ℝ) : barDiagDist p = match p.2 with
    | (b : ℝ) => ENNReal.ofReal ((b - p.1) / 2) | ⊤ => ⊤ := rfl

/-- Evaluation of `CategoryTheory.barDiagDist` on a finite-endpoint pair. -/
@[simp, grind =] lemma barDiagDist_coe (a b : ℝ) :
    barDiagDist (a, (b : WithTop ℝ)) = ENNReal.ofReal ((b - a) / 2) := rfl

/-- Evaluation of `CategoryTheory.barDiagDist` on an unbounded ray. -/
@[simp, grind =] lemma barDiagDist_top (a : ℝ) : barDiagDist (a, ⊤) = ⊤ := rfl

/-- Diagonal triangle inequality: `barDiagDist p ≤ barDist p q + barDiagDist q`. -/
theorem barDiagDist_le_barDist_add_barDiagDist (p q : ℝ × WithTop ℝ) :
    barDiagDist p ≤ barDist p q + barDiagDist q := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; cases b with
  | top => cases d <;> simp
  | coe b' =>
    cases d with
    | top => simp
    | coe d' =>
      simp only [barDiagDist_coe, barDist_coe_coe]
      refine (ENNReal.ofReal_le_ofReal (show (b' - a) / 2 ≤
        max |a - c| |b' - d'| + max ((d' - c) / 2) 0 by
          linarith [le_max_left |a - c| |b' - d'|, le_max_right |a - c| |b' - d'|,
            neg_le_abs (a - c), le_abs_self (b' - d'), le_max_left ((d' - c) / 2) 0])).trans ?_
      rw [ENNReal.ofReal_add (le_max_of_le_left (abs_nonneg _)) (le_max_right _ _)]
      refine add_le_add_right ?_ _
      by_cases hdc : 0 ≤ (d' - c) / 2
      · rw [max_eq_left hdc]
      · rw [max_eq_right (le_of_not_ge hdc), ENNReal.ofReal_zero]; exact bot_le

/-- A partial `δ`-matching (`0 ≤ δ`) between extended barcodes via `μ : ι₁ ≃. ι₂`. -/
def BarcodeMatching {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∃ μ : ι₁ ≃. ι₂, (∀ i j, μ i = some j → barDist (B i) (C j) ≤ ENNReal.ofReal δ) ∧
    (∀ i, μ i = none → barDiagDist (B i) ≤ ENNReal.ofReal δ) ∧
    (∀ j, μ.symm j = none → barDiagDist (C j) ≤ ENNReal.ofReal δ)

/-- Definitional characterization of `CategoryTheory.BarcodeMatching`. -/
@[grind =] lemma barcodeMatching_iff {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) (δ : ℝ) :
    BarcodeMatching B C δ ↔ 0 ≤ δ ∧ ∃ μ : ι₁ ≃. ι₂,
      (∀ i j, μ i = some j → barDist (B i) (C j) ≤ ENNReal.ofReal δ) ∧
      (∀ i, μ i = none → barDiagDist (B i) ≤ ENNReal.ofReal δ) ∧
      (∀ j, μ.symm j = none → barDiagDist (C j) ≤ ENNReal.ofReal δ) := Iff.rfl

/-- Any `BarcodeMatching` threshold is nonnegative. -/
lemma BarcodeMatching.nonneg {ι₁ : Type w₁} {ι₂ : Type w₂} {B : ι₁ → ℝ × WithTop ℝ}
    {C : ι₂ → ℝ × WithTop ℝ} {δ : ℝ} (h : BarcodeMatching B C δ) : 0 ≤ δ := h.1

/-- Reflexivity of `CategoryTheory.BarcodeMatching` at threshold `0`. -/
lemma BarcodeMatching.refl {ι : Type w₁} (B : ι → ℝ × WithTop ℝ) : BarcodeMatching B B 0 :=
  ⟨le_rfl, PEquiv.refl ι, by rintro i _ ⟨rfl⟩; simp, by simp, by simp⟩

/-- Symmetry of `CategoryTheory.BarcodeMatching`. -/
lemma BarcodeMatching.symm {ι₁ : Type w₁} {ι₂ : Type w₂} {B : ι₁ → ℝ × WithTop ℝ}
    {C : ι₂ → ℝ × WithTop ℝ} {δ : ℝ} (h : BarcodeMatching B C δ) : BarcodeMatching C B δ := by
  rcases h with ⟨hδ, μ, hp, hl, hr⟩
  exact ⟨hδ, μ.symm, fun j i hji ↦
    barDist_comm (C j) (B i) ▸ hp i j ((PEquiv.eq_some_iff μ).mp hji), hr, by simpa using hl⟩

/-- Triangle composition for `CategoryTheory.BarcodeMatching`. -/
theorem BarcodeMatching.trans {ι₁ : Type w₁} {ι₂ : Type w₂} {ι₃ : Type*}
    {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ} {D : ι₃ → ℝ × WithTop ℝ}
    {δ₁ δ₂ : ℝ} (h₁₂ : BarcodeMatching B C δ₁) (h₂₃ : BarcodeMatching C D δ₂) :
    BarcodeMatching B D (δ₁ + δ₂) := by
  rcases h₁₂ with ⟨hδ₁, μ₁₂, hp₁₂, hl₁₂, hr₁₂⟩; rcases h₂₃ with ⟨hδ₂, μ₂₃, hp₂₃, hl₂₃, hr₂₃⟩
  have hof : ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ = ENNReal.ofReal (δ₁ + δ₂) :=
    (ENNReal.ofReal_add hδ₁ hδ₂).symm
  refine ⟨add_nonneg hδ₁ hδ₂, μ₁₂.trans μ₂₃, fun i k hik ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_⟩
  · rcases (PEquiv.trans_eq_some μ₁₂ μ₂₃ i k).mp hik with ⟨j, hij, hjk⟩
    exact (barDist_triangle _ _ _).trans ((add_le_add (hp₁₂ i j hij) (hp₂₃ j k hjk)).trans_eq hof)
  · rcases hopt : μ₁₂ i with _ | j
    · exact (hl₁₂ i hopt).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hj : μ₂₃ j = none := by
        rcases h₂ : μ₂₃ j with _ | k
        · rfl
        · exact absurd ((PEquiv.trans_eq_some μ₁₂ μ₂₃ i k).mpr ⟨j, hopt, h₂⟩) (by simp [hi])
      exact (barDiagDist_le_barDist_add_barDiagDist _ _).trans
        ((add_le_add (hp₁₂ i j hopt) (hl₂₃ j hj)).trans_eq hof)
  · rw [PEquiv.symm_trans_rev] at hk; rcases hopt : μ₂₃.symm k with _ | j
    · exact (hr₂₃ k hopt).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have hj : μ₁₂.symm j = none := by
        rcases h₁ : μ₁₂.symm j with _ | i
        · rfl
        · exact absurd ((PEquiv.trans_eq_some μ₂₃.symm μ₁₂.symm k i).mpr ⟨j, hopt, h₁⟩)
            (by simp [hk])
      have hkj := barDist_comm (D k) (C j) ▸ hp₂₃ j k ((PEquiv.eq_some_iff μ₂₃).mp hopt)
      exact (barDiagDist_le_barDist_add_barDiagDist _ _).trans
        ((add_le_add hkj (hr₁₂ j hj)).trans_eq (by rw [add_comm, hof]))

private lemma barcodeMatching_comp_equiv_zero {α β : Type*} (D : β → ℝ × WithTop ℝ) (e : α ≃ β) :
    BarcodeMatching (D ∘ e) D 0 :=
  ⟨le_rfl, e.toPEquiv, fun _ _ hi ↦ by
    simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi; subst hi; simp,
    fun _ hi ↦ by simp only [Equiv.toPEquiv_apply, reduceCtorEq] at hi,
    fun _ hi ↦ by rw [← Equiv.toPEquiv_symm] at hi; simp at hi⟩

/-- Reindexing equivalence invariance of `CategoryTheory.BarcodeMatching`. -/
lemma BarcodeMatching.comp_equiv {ι₁ ι₁' ι₂ ι₂' : Type*} {B : ι₁ → ℝ × WithTop ℝ}
    {C : ι₂ → ℝ × WithTop ℝ} {δ : ℝ} (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) (h : BarcodeMatching B C δ) :
    BarcodeMatching (B ∘ e₁) (C ∘ e₂) δ := by
  simpa using ((barcodeMatching_comp_equiv_zero B e₁).trans h).trans
    (barcodeMatching_comp_equiv_zero C e₂).symm

/-- Extended bottleneck distance in `ℝ≥0∞` between extended barcodes `B` and `C`. -/
noncomputable def barcodeBottleneckDist {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) : ℝ≥0∞ :=
  sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) '' {δ : ℝ≥0 | BarcodeMatching B C δ})

/-- Definitional unfolding of `CategoryTheory.barcodeBottleneckDist`. -/
lemma barcodeBottleneckDist_def {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) : barcodeBottleneckDist B C =
      sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) '' {δ : ℝ≥0 | BarcodeMatching B C δ}) := rfl

/-- Any `BarcodeMatching B C δ` bounds `barcodeBottleneckDist B C` above by `ENNReal.ofReal δ`. -/
theorem barcodeBottleneckDist_le_of_matching {ι₁ : Type w₁} {ι₂ : Type w₂}
    {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ} {δ : ℝ}
    (h : BarcodeMatching B C δ) : barcodeBottleneckDist B C ≤ ENNReal.ofReal δ := by
  rw [ENNReal.ofReal_eq_coe_nnreal h.nonneg, barcodeBottleneckDist_def]
  exact sInf_le ⟨⟨δ, h.nonneg⟩, h, rfl⟩

/-- Self-distance under `CategoryTheory.barcodeBottleneckDist` is `0`. -/
@[simp] theorem barcodeBottleneckDist_self {ι : Type w₁} (B : ι → ℝ × WithTop ℝ) :
    barcodeBottleneckDist B B = 0 := nonpos_iff_eq_zero.mp <| by
  simpa only [ENNReal.ofReal_zero] using
    barcodeBottleneckDist_le_of_matching (BarcodeMatching.refl B)

/-- Symmetry of `CategoryTheory.barcodeBottleneckDist`. -/
theorem barcodeBottleneckDist_comm {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) :
    barcodeBottleneckDist B C = barcodeBottleneckDist C B := by
  rw [barcodeBottleneckDist_def, barcodeBottleneckDist_def,
    show {δ : ℝ≥0 | BarcodeMatching B C δ} = {δ : ℝ≥0 | BarcodeMatching C B δ} from
      Set.ext fun _ ↦ ⟨BarcodeMatching.symm, BarcodeMatching.symm⟩]

private lemma ennreal_le_add_sInf_iso {c a : ℝ≥0∞} {S : Set ℝ≥0∞} (h : ∀ b ∈ S, c ≤ a + b) :
    c ≤ a + sInf S := by
  by_contra! hlt; generalize hs₀ : sInf S = s₀ at hlt
  lift a to ℝ≥0 using ne_top_of_le_ne_top hlt.ne_top le_self_add
  lift s₀ to ℝ≥0 using ne_top_of_le_ne_top hlt.ne_top le_add_self
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hlt
  obtain ⟨b, hbS, hb⟩ := sInf_lt_iff.mp (show sInf S < ((s₀ + r : ℝ≥0) : ℝ≥0∞) by
    rw [hs₀, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right s₀ hr0)
  exact not_le_of_gt hr <| (h b hbS).trans ((add_le_add_right hb.le _).trans_eq
    (by rw [ENNReal.coe_add, ← add_assoc]))

/-- Triangle inequality for `CategoryTheory.barcodeBottleneckDist`. -/
theorem barcodeBottleneckDist_triangle {ι₁ : Type w₁} {ι₂ : Type w₂} {ι₃ : Type*}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) (D : ι₃ → ℝ × WithTop ℝ) :
    barcodeBottleneckDist B D ≤ barcodeBottleneckDist B C + barcodeBottleneckDist C D := by
  rw [barcodeBottleneckDist_def B C, barcodeBottleneckDist_def C D, add_comm]
  refine ennreal_le_add_sInf_iso fun x ⟨δ₁, h₁, hx⟩ ↦ ?_; subst hx; rw [add_comm]
  refine ennreal_le_add_sInf_iso fun y ⟨δ₂, h₂, hy⟩ ↦ ?_; subst hy
  rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal]
  exact barcodeBottleneckDist_le_of_matching (h₁.trans h₂)

/-- Reindexing equivalence invariance of `CategoryTheory.barcodeBottleneckDist`. -/
theorem barcodeBottleneckDist_comp_equiv {ι₁ ι₁' ι₂ ι₂' : Type*}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) :
    barcodeBottleneckDist (B ∘ e₁) (C ∘ e₂) = barcodeBottleneckDist B C := by
  rw [barcodeBottleneckDist_def, barcodeBottleneckDist_def,
    show {δ : ℝ≥0 | BarcodeMatching (B ∘ e₁) (C ∘ e₂) δ} = {δ : ℝ≥0 | BarcodeMatching B C δ} from
      Set.ext fun _ ↦ ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e₁.symm e₂.symm,
        fun h ↦ h.comp_equiv e₁ e₂⟩]

/-- `barcodeBottleneckDist B C = ⊤` iff no finite `δ : ℝ≥0` admits `BarcodeMatching B C δ`. -/
theorem barcodeBottleneckDist_eq_top_iff {ι₁ : Type w₁} {ι₂ : Type w₂}
    {B : ι₁ → ℝ × WithTop ℝ} {C : ι₂ → ℝ × WithTop ℝ} :
    barcodeBottleneckDist B C = ⊤ ↔ ∀ δ : ℝ≥0, ¬ BarcodeMatching B C δ := by
  rw [barcodeBottleneckDist_def, eq_top_iff, le_sInf_iff]
  exact ⟨fun h δ hM ↦ ENNReal.not_top_le_coe (h _ ⟨δ, hM, rfl⟩),
    fun h _ ⟨δ, hM, _⟩ ↦ absurd hM (h δ)⟩

private noncomputable def barHalfNN (p : ℝ × WithTop ℝ) : ℝ≥0 :=
  match p.2 with | ⊤ => 0 | (r : ℝ) => ⟨max ((r - p.1) / 2) 0, le_max_right _ _⟩

private lemma barDiagDist_le_barHalfNN {p : ℝ × WithTop ℝ} (hp : p.2 ≠ ⊤) :
    barDiagDist p ≤ (barHalfNN p : ℝ≥0∞) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hp
  rcases p with ⟨a, b⟩; dsimp only at hr; subst hr
  exact (ENNReal.ofReal_le_ofReal (le_max_left ((r - a) / 2) 0)).trans_eq
    (@ENNReal.ofReal_coe_nnreal (barHalfNN (a, (r : WithTop ℝ))))

/-- `barcodeBottleneckDist B C < ⊤` iff `B` and `C` have equally many unbounded (`⊤`) bars. -/
theorem barcodeBottleneckDist_lt_top_iff {ι₁ : Type w₁} {ι₂ : Type w₂} [Fintype ι₁] [Fintype ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ) :
    barcodeBottleneckDist B C < ⊤ ↔
      Fintype.card {i : ι₁ // (B i).2 = ⊤} = Fintype.card {j : ι₂ // (C j).2 = ⊤} := by
  classical
  constructor
  · intro hlt; rw [lt_top_iff_ne_top, ne_eq, barcodeBottleneckDist_eq_top_iff, not_forall] at hlt
    obtain ⟨δ, hM⟩ := hlt; rw [not_not] at hM; rcases hM with ⟨_, μ, hp, hl, hr⟩
    have hB : ∀ i, (B i).2 = ⊤ → ∃ j, μ i = some j ∧ (C j).2 = ⊤ := fun i hi ↦ by
      rcases h : μ i with _ | j
      · have hd := hl i h; rw [barDiagDist_def, hi] at hd; simp at hd
      · exact ⟨j, rfl, (barDist_lt_top_iff.mp (lt_of_le_of_lt (hp i j h) (by simp))).mp hi⟩
    have hC : ∀ j, (C j).2 = ⊤ → ∃ i, μ.symm j = some i ∧ (B i).2 = ⊤ := fun j hj ↦ by
      rcases h : μ.symm j with _ | i
      · have hd := hr j h; rw [barDiagDist_def, hj] at hd; simp at hd
      · exact ⟨i, rfl, (barDist_lt_top_iff.mp
          (lt_of_le_of_lt (hp i j ((PEquiv.eq_some_iff μ).mp h)) (by simp))).mpr hj⟩
    let fT : {i : ι₁ // (B i).2 = ⊤} → {j : ι₂ // (C j).2 = ⊤} :=
      fun i ↦ ⟨(hB i.1 i.2).choose, (hB i.1 i.2).choose_spec.2⟩
    let gT : {j : ι₂ // (C j).2 = ⊤} → {i : ι₁ // (B i).2 = ⊤} :=
      fun j ↦ ⟨(hC j.1 j.2).choose, (hC j.1 j.2).choose_spec.2⟩
    exact Fintype.card_congr ⟨fT, gT,
      fun i ↦ Subtype.ext <| Option.some.inj <| (hC (fT i).1 (fT i).2).choose_spec.1.symm.trans
        ((PEquiv.eq_some_iff μ).mpr (hB i.1 i.2).choose_spec.1),
      fun j ↦ Subtype.ext <| Option.some.inj <| (hB (gT j).1 (gT j).2).choose_spec.1.symm.trans
        ((PEquiv.eq_some_iff μ).mp (hC j.1 j.2).choose_spec.1)⟩
  · intro hcard; let e := Fintype.equivOfCardEq hcard
    let μ : ι₁ ≃. ι₂ :=
      { toFun := fun i ↦ if hi : (B i).2 = ⊤ then some (e ⟨i, hi⟩).1 else none
        invFun := fun j ↦ if hj : (C j).2 = ⊤ then some (e.symm ⟨j, hj⟩).1 else none
        inv := fun i j ↦ by
          by_cases hi : (B i).2 = ⊤ <;> by_cases hj : (C j).2 = ⊤
          · simp only [hi, hj, ↓reduceDIte, Option.some.injEq]
            exact ⟨by rintro rfl; simp, by rintro rfl; simp⟩
          · simp only [hi, hj, ↓reduceDIte, Option.some.injEq, reduceCtorEq]
            exact ⟨False.elim, fun h ↦ hj (h ▸ (e ⟨i, hi⟩).2)⟩
          · simp only [hi, hj, ↓reduceDIte, Option.some.injEq, reduceCtorEq]
            exact ⟨fun h ↦ hi (h ▸ (e.symm ⟨j, hj⟩).2), False.elim⟩
          · simp only [hi, hj, ↓reduceDIte, reduceCtorEq] }
    let f₁ : {i : ι₁ // (B i).2 = ⊤} → ℝ≥0 := fun p ↦ ⟨|(B p.1).1 - (C (e p).1).1|, abs_nonneg _⟩
    let S : Finset ℝ≥0 := insert 0 ((Finset.univ.image f₁) ∪
      ((Finset.univ.image fun i ↦ barHalfNN (B i)) ∪ (Finset.univ.image fun j ↦ barHalfNN (C j))))
    let δ : ℝ≥0 := S.sup' (Finset.insert_nonempty _ _) id
    have hM : BarcodeMatching B C δ := ⟨δ.coe_nonneg, μ, fun i j hij ↦ by
      by_cases hi : (B i).2 = ⊤
      · simp only [μ, PEquiv.coe_mk_apply, hi, ↓reduceDIte, Option.some.injEq] at hij; subst hij
        rw [barDist_def]; simp only [hi, (e ⟨i, hi⟩).2, ENNReal.ofReal_coe_nnreal]
        rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _), ENNReal.coe_le_coe]
        exact Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem f₁ (Finset.mem_univ (⟨i, hi⟩ : {i : ι₁ // (B i).2 = ⊤})))))
      · simp [μ, hi] at hij, fun i hi ↦
      (barDiagDist_le_barHalfNN fun htop ↦ by simp [μ, htop] at hi).trans
        ((ENNReal.coe_le_coe.mpr (Finset.le_sup' id (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))).trans_eq
          (@ENNReal.ofReal_coe_nnreal δ).symm), fun j hj ↦
      (barDiagDist_le_barHalfNN fun htop ↦ by simp [μ, PEquiv.symm, htop] at hj).trans
        ((ENNReal.coe_le_coe.mpr (Finset.le_sup' id (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))).trans_eq
          (@ENNReal.ofReal_coe_nnreal δ).symm)⟩
    exact lt_of_le_of_lt ((barcodeBottleneckDist_le_of_matching hM).trans_eq
      (@ENNReal.ofReal_coe_nnreal δ)) ENNReal.coe_lt_top

end BottleneckDistance

section UpperBound

/-! ### Upper Bound (`d_I ≤ d_B`) via Coproduct Interleavings -/

private noncomputable def iocTopStalkIso {F : Type u} [Ring F] {a c : ℝ} {b d : WithTop ℝ}
    {p q : ℝ} (hp : p ∈ Set.IocTop a b) (hq : q ∈ Set.IocTop c d) :
    (intervalModule F (Set.IocTop a b)).obj p ⟶ (intervalModule F (Set.IocTop c d)).obj q :=
  (intervalModuleObjIso F hp).hom ≫ (intervalModuleObjIso F hq).inv

private lemma iocTop_shift_mem {a c : ℝ} {b d : WithTop ℝ} {δ : ℝ≥0}
    (hpq : barDist (a, b) (c, d) ≤ (δ : ℝ≥0∞)) : |a - c| ≤ (δ : ℝ) ∧
    (∀ x : ℝ, (x + (δ : ℝ) : WithTop ℝ) ≤ d → (x : WithTop ℝ) ≤ b) ∧
    (∀ x : ℝ, (x + (δ : ℝ) : WithTop ℝ) ≤ b → (x : WithTop ℝ) ≤ d) := by
  cases b <;> cases d <;> try (simp at hpq; done)
  · simp only [barDist_top_top, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _), ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at hpq; exact ⟨hpq, fun _ _ ↦ le_top, fun _ _ ↦ le_top⟩
  · rename_i b' d'
    simp only [barDist_coe_coe, ENNReal.ofReal_eq_coe_nnreal (le_max_of_le_left (abs_nonneg _)),
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hpq
    have hbd := (le_max_right _ _).trans hpq
    exact ⟨(le_max_left _ _).trans hpq,
      fun x hx ↦ by
        norm_cast at hx; rw [WithTop.coe_le_coe]; linarith [(abs_sub_le_iff.mp hbd).2],
      fun x hx ↦ by
        norm_cast at hx; rw [WithTop.coe_le_coe]; linarith [(abs_sub_le_iff.mp hbd).1]⟩

private noncomputable def iocTopShiftMap (F : Type u) [Ring F]
    (a : ℝ) (b : WithTop ℝ) (c : ℝ) (d : WithTop ℝ) (δ : ℝ≥0) (t : ℝ) :
    (intervalModule F (Set.IocTop a b)).obj t ⟶
      (intervalModule F (Set.IocTop c d)).obj (t + Preorder.realShiftRay δ) := by
  classical
  exact if h : t ∈ Set.IocTop a b ∧ t + Preorder.realShiftRay δ ∈ Set.IocTop c d then
    iocTopStalkIso h.1 h.2 else 0

private noncomputable def iocTopShiftNatTrans (F : Type u) [Ring F]
    {p q : ℝ × WithTop ℝ} {δ : ℝ≥0} (hpq : barDist p q ≤ (δ : ℝ≥0∞)) :
    intervalModule F (Set.IocTop p.1 p.2) ⟶
      Preorder.shiftFunctor (Preorder.realShiftRay δ) ⋙
        intervalModule F (Set.IocTop q.1 q.2) where
  app t := iocTopShiftMap F p.1 p.2 q.1 q.2 δ t
  naturality {t₁ t₂} f := by
    classical
    by_cases ht₁ : t₁ ∈ Set.IocTop p.1 p.2
    · by_cases ht₂d : t₂ + Preorder.realShiftRay δ ∈ Set.IocTop q.1 q.2
      · have hsm := iocTop_shift_mem hpq
        have ht₂ : t₂ ∈ Set.IocTop p.1 p.2 :=
          ⟨ht₁.1.trans_le f.le, hsm.2.1 t₂ (by
            have h' := ht₂d.2; simp only [Preorder.realShiftRay_apply] at h'; norm_cast at h' ⊢)⟩
        have ht₁d : t₁ + Preorder.realShiftRay δ ∈ Set.IocTop q.1 q.2 :=
          ⟨by simp only [Preorder.realShiftRay_apply]
              linarith [(abs_sub_le_iff.mp hsm.1).2, ht₁.1],
            (WithTop.coe_le_coe.mpr (by
              simp only [Preorder.realShiftRay_apply]; linarith [f.le])).trans ht₂d.2⟩
        dsimp only [iocTopShiftMap]
        split_ifs with h₁ h₂
        · refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
            (intervalModuleObjLinearEquiv F h₁.2).injective ?_
          change (intervalModuleObjLinearEquiv F h₁.2)
              ((iocTopStalkIso h₁.1 h₁.2).hom (((intervalModule F _).map f).hom x)) =
            (intervalModuleObjLinearEquiv F h₁.2)
              (((intervalModule F _).map (homOfLE (add_le_add_left f.le _))).hom
                ((iocTopStalkIso h₂.1 h₂.2).hom x))
          simp only [iocTopStalkIso, ModuleCat.hom_comp, LinearMap.comp_apply,
            intervalModuleObjIso_hom, intervalModuleObjIso_inv, ModuleCat.hom_ofHom,
            LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          rw [intervalModuleObjLinearEquiv_map_apply F f h₂.1 h₁.1 x,
            intervalModuleObjLinearEquiv_map_apply F (homOfLE (add_le_add_left f.le _)) h₂.2 h₁.2,
            LinearEquiv.apply_symm_apply]
        · exact absurd ⟨ht₁, ht₁d⟩ h₂
        · exact absurd ⟨ht₂, ht₂d⟩ h₁
        · exact absurd ⟨ht₂, ht₂d⟩ h₁
      · exact (isZero_intervalModule_obj_of_notMem F ht₂d).eq_of_tgt _ _
    · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _

private noncomputable def matchShiftNatTrans (F : Type u) [Ring F] {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)]
    {δ : ℝ≥0} (μ : ι₁ ≃. ι₂) (hp : ∀ i j, μ i = some j → barDist (B i) (C j) ≤ (δ : ℝ≥0∞)) :
    (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)) ⟶
      Preorder.shiftFunctor (Preorder.realShiftRay δ) ⋙
        (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)) :=
  Sigma.desc fun i ↦ if h : (μ i).isSome then
    iocTopShiftNatTrans F (hp i _ (Option.get_mem h)) ≫ Functor.whiskerLeft _
      (Sigma.ι (fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)) ((μ i).get h)) else 0

private lemma matchShiftNatTrans_tri {F : Type u} [Ring F] {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)]
    {δ : ℝ≥0} (μ : ι₁ ≃. ι₂)
    (hp : ∀ i j, μ i = some j → barDist (B i) (C j) ≤ (δ : ℝ≥0∞))
    (hps : ∀ j i, μ.symm j = some i → barDist (C j) (B i) ≤ (δ : ℝ≥0∞))
    (hl : ∀ i, μ i = none → barDiagDist (B i) ≤ (δ : ℝ≥0∞)) (t : ℝ) :
    (matchShiftNatTrans F B C μ hp).app t ≫
        (matchShiftNatTrans F C B μ.symm hps).app (t + Preorder.realShiftRay δ) =
      (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)).map (homOfLE
        ((le_add_of_nonneg_right (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)).trans
        (le_add_of_nonneg_right (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)))) := by
  classical
  let X := fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)
  let Y := fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)
  let S := Preorder.shiftFunctor (Preorder.realShiftRay δ)
  let hδ : 0 ≤ Preorder.realShiftRay δ := monotone_shift_nonneg Preorder.monotone_realShiftRay δ
  let hple (p : ℝ) : p ≤ p + Preorder.realShiftRay δ + Preorder.realShiftRay δ :=
    (le_add_of_nonneg_right hδ).trans (le_add_of_nonneg_right hδ)
  have hnat : matchShiftNatTrans F B C μ hp ≫
      Functor.whiskerLeft S (matchShiftNatTrans F C B μ.symm hps) =
      ({ app := fun p ↦ (∐ X).map (homOfLE (hple p)),
         naturality := fun {_ _} _ ↦ by
           simp only [Functor.comp_obj, Functor.comp_map, S, Preorder.shiftFunctor_obj,
             Preorder.shiftFunctor_map, ← (∐ X).map_comp]
           exact congrArg (∐ X).map (Subsingleton.elim _ _) } :
        ∐ X ⟶ (S ⋙ S) ⋙ ∐ X) := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [← Category.assoc, matchShiftNatTrans, Sigma.ι_comp_desc]
    by_cases hsome : (μ i).isSome
    · simp only [hsome, ↓reduceDIte]; let j := (μ i).get hsome
      have hij : μ i = some j := Option.get_mem hsome
      have hsymm : μ.symm j = some i := (PEquiv.eq_some_iff μ).mpr hij
      refine NatTrans.ext (funext fun p ↦ ?_)
      let q := p + Preorder.realShiftRay δ; let r := q + Preorder.realShiftRay δ
      have hnat_ψ : (Sigma.ι Y j).app q ≫ (matchShiftNatTrans F C B μ.symm hps).app q =
          iocTopShiftMap F (C j).1 (C j).2 (B i).1 (B i).2 δ q ≫ (Sigma.ι X i).app r := by
        have h' := congrArg (fun α : Y j ⟶ S ⋙ ∐ X ↦ α.app q)
          (Sigma.ι_comp_desc (fun j' ↦ if h : (μ.symm j').isSome then
            iocTopShiftNatTrans F (hps j' _ (Option.get_mem h)) ≫
              Functor.whiskerLeft S (Sigma.ι X ((μ.symm j').get h)) else 0) j)
        have hs' : (μ.symm j).isSome := by simp [hsymm]
        have heq_j : (μ.symm j).get hs' = i := Option.get_of_mem hs' hsymm
        refine h'.trans ?_
        simp only [hs', ↓reduceDIte, NatTrans.comp_app, Functor.whiskerLeft_app,
          Functor.comp_obj, S, Preorder.shiftFunctor_obj, iocTopShiftNatTrans]
        generalize (μ.symm j).get hs' = k at heq_j ⊢; subst heq_j; rfl
      have htri : iocTopShiftMap F (B i).1 (B i).2 (C j).1 (C j).2 δ p ≫
          iocTopShiftMap F (C j).1 (C j).2 (B i).1 (B i).2 δ q =
            (X i).map (homOfLE (hple p)) := by
        dsimp only [iocTopShiftMap, X]
        by_cases ht₁ : p ∈ Set.IocTop (B i).1 (B i).2
        · by_cases ht₂ : r ∈ Set.IocTop (B i).1 (B i).2
          · have h1 := iocTop_shift_mem (hp i j hij)
            have htd : q ∈ Set.IocTop (C j).1 (C j).2 := ⟨by
                simp only [q, Preorder.realShiftRay_apply]
                linarith [(abs_sub_le_iff.mp h1.1).2, ht₁.1],
              h1.2.2 q (by have h2 := ht₂.2; norm_cast at h2 ⊢)⟩
            split_ifs with h₁ h₂
            · rw [iocTopStalkIso, iocTopStalkIso, Category.assoc, Iso.inv_hom_id_assoc]
              refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
                (intervalModuleObjLinearEquiv F h₂.2).injective ?_
              simp only [ModuleCat.comp_apply, intervalModuleObjIso_hom, intervalModuleObjIso_inv,
                ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
              exact (intervalModuleObjLinearEquiv_map_apply F (homOfLE _) h₁.1 h₂.2 x).symm
            · exact absurd ⟨htd, ht₂⟩ h₂
            · exact absurd ⟨ht₁, htd⟩ h₁
            · exact absurd ⟨ht₁, htd⟩ h₁
          · exact (isZero_intervalModule_obj_of_notMem F ht₂).eq_of_tgt _ _
        · exact (isZero_intervalModule_obj_of_notMem F ht₁).eq_of_src _ _
      exact ((Category.assoc _ _ _).trans (congrArg _ hnat_ψ)).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) htri)).trans
          ((Sigma.ι X i).naturality _))
    · simp only [hsome, Bool.false_eq_true, ↓reduceDIte, Limits.zero_comp]
      refine NatTrans.ext (funext fun p ↦ ?_)
      have hdiag := hl i (Option.not_isSome_iff_eq_none.mp hsome)
      have hzero : (X i).map (homOfLE (hple p)) = 0 := by
        cases hbi2 : (B i).2 with
        | top =>
          rw [barDiagDist_def, hbi2] at hdiag
          exact False.elim (ENNReal.not_top_le_coe hdiag)
        | coe r =>
          have hdiag' : ENNReal.ofReal ((r - (B i).1) / 2) ≤ (δ : ℝ≥0∞) := by
            simpa only [barDiagDist_def, hbi2] using hdiag
          have hδ' : (r - (B i).1) / 2 ≤ (δ : ℝ) := by
            by_cases hra : 0 ≤ (r - (B i).1) / 2
            · rwa [ENNReal.ofReal_eq_coe_nnreal hra, ENNReal.coe_le_coe,
                ← NNReal.coe_le_coe] at hdiag'
            · linarith [NNReal.coe_nonneg δ]
          by_cases ht : p ∈ Set.IocTop (B i).1 (B i).2
          · exact intervalModule_map_eq_zero_of_notMem_right F _ fun hm ↦ by
              simp only [Set.mem_IocTop_iff, hbi2, WithTop.coe_le_coe,
                Preorder.realShiftRay_apply] at ht hm; linarith
          · exact intervalModule_map_eq_zero_of_notMem_left F _ ht
      change (0 : (X i).obj p ⟶ _) = (Sigma.ι X i).app p ≫ (∐ X).map (homOfLE (hple p))
      rw [← (Sigma.ι X i).naturality (homOfLE (hple p)), hzero, Limits.zero_comp]
  exact congrArg (fun α : ∐ X ⟶ (S ⋙ S) ⋙ ∐ X ↦ α.app t) hnat

/-- **Bottleneck upper bound (`d_I ≤ d_B`)**: over any ring `F`, the 1-parameter interleaving
distance between two finite direct sums of `Set.IocTop` interval persistence modules is bounded
above by `barcodeBottleneckDist B C`. -/
theorem realInterleavingDist_directSum_IocTop_le_barcodeBottleneckDist
    (F : Type u) [Ring F] {ι₁ : Type w₁} {ι₂ : Type w₂}
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)] :
    realInterleavingDist (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2))
      (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)) ≤
      barcodeBottleneckDist B C := by
  rw [barcodeBottleneckDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨_, μ, hp, hl, hr⟩, rfl⟩; rw [realInterleavingDist_def]
  have hp₁ : ∀ i j, μ i = some j → barDist (B i) (C j) ≤ (δ : ℝ≥0∞) := fun i j hij ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using hp i j hij
  have hp₂ : ∀ j i, μ.symm j = some i → barDist (C j) (B i) ≤ (δ : ℝ≥0∞) := fun j i hji ↦
    barDist_comm (C j) (B i) ▸ hp₁ i j ((PEquiv.eq_some_iff μ).mp hji)
  have hl' : ∀ i, μ i = none → barDiagDist (B i) ≤ (δ : ℝ≥0∞) := fun i hi ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using hl i hi
  have hr' : ∀ j, μ.symm j = none → barDiagDist (C j) ≤ (δ : ℝ≥0∞) := fun j hj ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using hr j hj
  exact interleavingDist_le_of_interleaving
    (Interleaving.ofNatTransPair (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)
      (matchShiftNatTrans F B C μ hp₁) (matchShiftNatTrans F C B μ.symm hp₂)
      (fun t ↦ matchShiftNatTrans_tri B C μ hp₁ hp₂ hl' t)
      (fun t ↦ matchShiftNatTrans_tri C B μ.symm hp₂ hp₁ hr' t))

end UpperBound

section FiniteTypeAndGabriel

/-! ### Finite-Type Diagrams and Gabriel $A_N$ Decomposition -/

/-- A 1-parameter persistence module `M : ℝ ⥤ ModuleCat.{u} F` is of finite type if every stalk is
finitely generated, `M.obj t` vanishes for `t ≤ T₀`, and outside a finite set `pts : Finset ℝ`
every internal transition `M.map (homOfLE h)` (`s ≤ t`) is an isomorphism. -/
def IsFiniteTypeDiagram {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) : Prop :=
  (∀ t : ℝ, Module.Finite F (M.obj t)) ∧ ∃ (T₀ : ℝ) (pts : Finset ℝ),
    (∀ t ≤ T₀, IsZero (M.obj t)) ∧
    (∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ c ∈ pts, c < s ∨ t ≤ c) → IsIso (M.map (homOfLE h)))

/-- Definitional unfolding of `CategoryTheory.IsFiniteTypeDiagram`. -/
lemma isFiniteTypeDiagram_def {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) :
    IsFiniteTypeDiagram M ↔ (∀ t : ℝ, Module.Finite F (M.obj t)) ∧ ∃ (T₀ : ℝ) (pts : Finset ℝ),
      (∀ t ≤ T₀, IsZero (M.obj t)) ∧
      (∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ c ∈ pts, c < s ∨ t ≤ c) → IsIso (M.map (homOfLE h))) := Iff.rfl

/-- Natural isomorphism invariance of `CategoryTheory.IsFiniteTypeDiagram`. -/
theorem isFiniteTypeDiagram_of_iso {F : Type u} [Ring F] {M N : ℝ ⥤ ModuleCat.{u} F}
    (e : M ≅ N) (hM : IsFiniteTypeDiagram M) : IsFiniteTypeDiagram N := by
  rcases hM with ⟨hfin, T₀, pts, hzero, hiso⟩
  refine ⟨fun t ↦ (Module.Finite.equiv_iff (e.app t).toLinearEquiv).mp (hfin t),
    T₀, pts, fun t ht ↦ (hzero t ht).of_iso (e.app t).symm, fun s t h hpts ↦ ?_⟩
  have : IsIso (M.map (homOfLE h)) := hiso h hpts
  have hnat : N.map (homOfLE h) = (e.app s).inv ≫ M.map (homOfLE h) ≫ e.hom.app t := by
    rw [e.hom.naturality (homOfLE h)]; change N.map _ = e.inv.app s ≫ e.hom.app s ≫ N.map _
    rw [← Category.assoc, e.inv_hom_id_app, Category.id_comp]
  rw [hnat]; infer_instance

private lemma subsingleton_of_isZero_mod {F : Type u} [Ring F] {V : ModuleCat.{u} F}
    (hz : IsZero V) : Subsingleton V :=
  ⟨fun x y ↦ by
    have h := (IsZero.iff_id_eq_zero _).mp hz
    exact (congrArg (fun f : V ⟶ V ↦ f.hom x) h).trans
      (congrArg (fun f : V ⟶ V ↦ f.hom y) h).symm⟩

/-- The zero persistence module is of finite type. -/
theorem isFiniteTypeDiagram_zero {F : Type u} [Ring F] :
    IsFiniteTypeDiagram (0 : ℝ ⥤ ModuleCat.{u} F) :=
  ⟨fun t ↦ ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by
      rw [(subsingleton_of_isZero_mod (Functor.zero_obj t)).elim x 0]
      exact Submodule.zero_mem _⟩⟩,
    0, ∅, fun t _ ↦ Functor.zero_obj t,
    fun _ _ _ _ ↦ ⟨0, (Functor.zero_obj _).eq_of_src _ _, (Functor.zero_obj _).eq_of_tgt _ _⟩⟩

private noncomputable def biprodObjLinearEquiv {P : Type*} [Preorder P] {F : Type u} [Ring F]
    (M N : P ⥤ ModuleCat.{u} F) (t : P) : (M ⊞ N).obj t ≃ₗ[F] M.obj t × N.obj t where
  toFun x := (((biprod.fst : M ⊞ N ⟶ M).app t).hom x, ((biprod.snd : M ⊞ N ⟶ N).app t).hom x)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun p := ((biprod.inl : M ⟶ M ⊞ N).app t).hom p.1 + ((biprod.inr : N ⟶ M ⊞ N).app t).hom p.2
  left_inv x := by
    simpa only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using
      congrArg (fun α : M ⊞ N ⟶ M ⊞ N ↦ (α.app t).hom x) (biprod.total (X := M) (Y := N))
  right_inv p := by
    ext <;> simp only [map_add]
    · simpa only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_zero, ModuleCat.hom_comp,
        ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.zero_apply, add_zero] using congrArg₂ (· + ·)
        (congrArg (fun α : M ⟶ M ↦ (α.app t).hom p.1) (biprod.inl_fst (X := M) (Y := N)))
        (congrArg (fun α : N ⟶ M ↦ (α.app t).hom p.2) (biprod.inr_fst (X := M) (Y := N)))
    · simpa only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_zero, ModuleCat.hom_comp,
        ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.zero_apply, zero_add] using congrArg₂ (· + ·)
        (congrArg (fun α : M ⟶ N ↦ (α.app t).hom p.1) (biprod.inl_snd (X := M) (Y := N)))
        (congrArg (fun α : N ⟶ N ↦ (α.app t).hom p.2) (biprod.inr_snd (X := M) (Y := N)))

/-- Finite-type persistence modules are closed under binary biproducts. -/
theorem isFiniteTypeDiagram_biprod {F : Type u} [Ring F]
    {M N : ℝ ⥤ ModuleCat.{u} F} (hM : IsFiniteTypeDiagram M) (hN : IsFiniteTypeDiagram N) :
    IsFiniteTypeDiagram (M ⊞ N) := by
  rcases hM with ⟨hfinM, TM, ptsM, hzeroM, hisoM⟩; rcases hN with ⟨hfinN, TN, ptsN, hzeroN, hisoN⟩
  refine ⟨fun t ↦ (Module.Finite.equiv_iff (biprodObjLinearEquiv M N t)).mpr
      (@Module.Finite.prod F _ _ _ _ _ _ _ (hfinM t) (hfinN t)),
    min TM TN, ptsM ∪ ptsN, fun t ht ↦ (IsZero.iff_id_eq_zero _).mpr <| by
      have htot := congrArg (fun α : M ⊞ N ⟶ M ⊞ N ↦ α.app t) (biprod.total (X := M) (Y := N))
      change ((biprod.fst : M ⊞ N ⟶ M).app t ≫ (biprod.inl : M ⟶ M ⊞ N).app t +
        (biprod.snd : M ⊞ N ⟶ N).app t ≫ (biprod.inr : N ⟶ M ⊞ N).app t) = 𝟙 _ at htot
      rw [(hzeroM t (ht.trans (min_le_left _ _))).eq_of_tgt ((biprod.fst : M ⊞ N ⟶ M).app t) 0,
        (hzeroN t (ht.trans (min_le_right _ _))).eq_of_tgt ((biprod.snd : M ⊞ N ⟶ N).app t) 0,
        Limits.zero_comp, Limits.zero_comp, add_zero] at htot; exact htot.symm,
    fun s t h hpts ↦ ?_⟩
  have : IsIso (M.map (homOfLE h)) := hisoM h fun c hc ↦ hpts c (Finset.mem_union_left _ hc)
  have : IsIso (N.map (homOfLE h)) := hisoN h fun c hc ↦ hpts c (Finset.mem_union_right _ hc)
  refine ⟨((biprod.fst : M ⊞ N ⟶ M).app t ≫ inv (M.map (homOfLE h)) ≫
      (biprod.inl : M ⟶ M ⊞ N).app s) +
    ((biprod.snd : M ⊞ N ⟶ N).app t ≫ inv (N.map (homOfLE h)) ≫
      (biprod.inr : N ⟶ M ⊞ N).app s), ?_, ?_⟩
  · rw [Preadditive.comp_add]; simp_rw [← Category.assoc]
    rw [(biprod.fst : M ⊞ N ⟶ M).naturality, (biprod.snd : M ⊞ N ⟶ N).naturality]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    exact congrArg (fun α : M ⊞ N ⟶ M ⊞ N ↦ α.app s) (biprod.total (X := M) (Y := N))
  · rw [Preadditive.add_comp]; simp_rw [Category.assoc]
    rw [← (biprod.inl : M ⟶ M ⊞ N).naturality, ← (biprod.inr : N ⟶ M ⊞ N).naturality]
    simp_rw [← Category.assoc]; simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact congrArg (fun α : M ⊞ N ⟶ M ⊞ N ↦ α.app t) (biprod.total (X := M) (Y := N))

/-- Every interval persistence module `intervalModule F (Set.IocTop a b)` is finite-type. -/
theorem isFiniteTypeDiagram_intervalModule_IocTop (F : Type u) [Ring F]
    (a : ℝ) (b : WithTop ℝ) : IsFiniteTypeDiagram (intervalModule F (Set.IocTop a b)) := by
  let pts : Finset ℝ := match b with | ⊤ => {a} | (r : ℝ) => {a, r}
  refine ⟨fun t ↦ instFiniteIntervalModuleObj F (Set.IocTop a b) t, a, pts,
    fun t ht ↦ isZero_intervalModule_obj_of_notMem F fun hm ↦ not_lt_of_ge ht hm.1,
    fun s t h hpts ↦ ?_⟩
  by_cases hs : s ∈ Set.IocTop a b
  · refine isIso_intervalModule_map_of_mem F (homOfLE h) hs ⟨hs.1.trans_le h, ?_⟩
    cases hb : b with | top => exact le_top | coe r =>
      rcases hpts r (by simp [pts, hb]) with hlt | hle
      · exact absurd hlt (not_lt_of_ge (WithTop.coe_le_coe.mp (hb ▸ hs.2)))
      · exact WithTop.coe_le_coe.mpr hle
  · by_cases ht : t ∈ Set.IocTop a b
    · rcases hpts a (by cases b <;> simp [pts]) with hlt | hle
      · exact absurd hlt (not_lt_of_ge (by
          by_contra! has; exact hs ⟨has, (WithTop.coe_le_coe.mpr h).trans ht.2⟩))
      · exact absurd hle (not_le_of_gt ht.1)
    · exact ⟨0, (isZero_intervalModule_obj_of_notMem F hs).eq_of_src _ _,
        (isZero_intervalModule_obj_of_notMem F ht).eq_of_tgt _ _⟩

private lemma sigma_ι_congr {ι : Type*} {C : Type*} [Category* C] (Y : ι → C) [HasCoproduct Y]
    {i j : ι} (h : i = j) : eqToHom (congrArg Y h) ≫ Sigma.ι Y j = Sigma.ι Y i := by subst h; simp

private noncomputable def coprodEquivIso {C : Type*} [Category* C] {ι₁ ι₂ : Type*}
    (Y : ι₁ → C) (e : ι₂ ≃ ι₁) [HasCoproduct Y] [HasCoproduct fun k : ι₂ ↦ Y (e k)] :
    (∐ fun i : ι₁ ↦ Y i) ≅ (∐ fun k : ι₂ ↦ Y (e k)) where
  hom := Sigma.desc fun i ↦ eqToHom (congrArg Y (e.apply_symm_apply i).symm) ≫
    Sigma.ι (fun k ↦ Y (e k)) (e.symm i)
  inv := Sigma.desc fun k ↦ Sigma.ι Y (e k)
  hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by
    rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
    exact sigma_ι_congr Y (e.apply_symm_apply i).symm
  inv_hom_id := Sigma.hom_ext _ _ fun k ↦ by
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.comp_id]
    exact sigma_ι_congr (fun k' ↦ Y (e k')) (e.symm_apply_apply k).symm

private noncomputable def coprodFinZeroIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (Z : Fin 0 → C) [HasCoproduct Z] : (∐ Z) ≅ 0 :=
  ((IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun k ↦ k.elim0)).isoZero

private noncomputable def coprodFinSuccIso {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {n : ℕ} (Z : Fin (n + 1) → C)
    [HasCoproduct Z] [HasCoproduct fun k : Fin n ↦ Z k.succ] :
    (∐ fun k : Fin (n + 1) ↦ Z k) ≅ Z 0 ⊞ (∐ fun k : Fin n ↦ Z k.succ) where
  hom := Sigma.desc (Fin.cases biprod.inl fun k ↦ Sigma.ι (fun j : Fin n ↦ Z j.succ) k ≫
    biprod.inr)
  inv := biprod.desc (Sigma.ι Z 0) (Sigma.desc fun k : Fin n ↦ Sigma.ι Z k.succ)
  hom_inv_id := Sigma.hom_ext _ _ (Fin.cases (by simp) fun k ↦ by simp)
  inv_hom_id := biprod.hom_ext' _ _ (by simp)
    (by
      rw [← Category.assoc, biprod.inr_desc, Category.comp_id]
      exact Sigma.hom_ext _ _ fun k ↦ by simp)

/-- Every finite direct sum of `Set.IocTop` interval persistence modules is finite-type. -/
theorem isFiniteTypeDiagram_directSum_IocTop (F : Type u) [Ring F]
    {ι : Type w₁} [Finite ι] (B : ι → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)] :
    IsFiniteTypeDiagram (∐ fun i : ι ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)) := by
  let _ := Fintype.ofFinite ι; let e := (Fintype.equivFin ι).symm
  refine isFiniteTypeDiagram_of_iso (coprodEquivIso
    (fun i ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)) e).symm ?_
  have hfin : ∀ (n : ℕ) (D : Fin n → ℝ × WithTop ℝ),
      IsFiniteTypeDiagram (∐ fun k : Fin n ↦ intervalModule F (Set.IocTop (D k).1 (D k).2)) := by
    intro n; induction n with
    | zero =>
      intro D
      exact isFiniteTypeDiagram_of_iso (coprodFinZeroIso _).symm isFiniteTypeDiagram_zero
    | succ n ih =>
      intro D; exact isFiniteTypeDiagram_of_iso (coprodFinSuccIso _).symm
        (isFiniteTypeDiagram_biprod (isFiniteTypeDiagram_intervalModule_IocTop F (D 0).1 (D 0).2)
          (ih fun k ↦ D k.succ))
  exact hfin (Fintype.card ι) (B ∘ e)

private def segRight {m : ℕ} (c : Fin m ↪o ℝ) (k : Fin m) : WithTop ℝ :=
  if hk : k.1 + 1 < m then (c ⟨k.1 + 1, hk⟩ : WithTop ℝ) else ⊤

private def segSample {m : ℕ} (c : Fin m ↪o ℝ) (k : Fin m) : ℝ :=
  if hk : k.1 + 1 < m then c ⟨k.1 + 1, hk⟩ else c k + 1

private lemma segSample_mem {m : ℕ} (c : Fin m ↪o ℝ) (k : Fin m) :
    segSample c k ∈ Set.IocTop (c k) (segRight c k) := by
  dsimp only [segRight, segSample]; split_ifs with hk
  · exact ⟨c.strictMono (Nat.lt_succ_self k.1), le_rfl⟩
  · exact ⟨lt_add_one _, le_top⟩

private lemma monotone_segSample {m : ℕ} (c : Fin m ↪o ℝ) : Monotone (segSample c) := by
  intro k₁ k₂ hle; dsimp only [segSample]; split_ifs with h₁ h₂
  · exact c.monotone (Nat.succ_le_succ hle)
  · exact (c.monotone (show (⟨k₁.1 + 1, h₁⟩ : Fin m) ≤ k₂ by omega)).trans (lt_add_one _).le
  · omega
  · have : k₁ = k₂ := Fin.ext (by omega); subst this; exact le_rfl

private lemma monotone_segRight {m : ℕ} (c : Fin m ↪o ℝ) : Monotone (segRight c) := by
  intro k₁ k₂ hle; dsimp only [segRight]; split_ifs with h₁ h₂
  · exact WithTop.coe_le_coe.mpr (c.monotone (Nat.succ_le_succ hle))
  · exact le_top
  · omega
  · exact le_rfl

private lemma exists_seg_of_gt {m : ℕ} (hm : 0 < m) (c : Fin m ↪o ℝ)
    {t : ℝ} (ht : c ⟨0, hm⟩ < t) : ∃ k : Fin m, t ∈ Set.IocTop (c k) (segRight c k) := by
  let s := Finset.univ.filter fun j : Fin m ↦ c j < t
  have hs : s.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
  dsimp only [segRight]; split_ifs with hk
  · rw [WithTop.coe_le_coe]; by_contra! hlt
    exact absurd (s.le_max' ⟨(s.max' hs).1 + 1, hk⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt⟩)) (not_le_of_gt (Nat.lt_succ_self _))
  · exact le_top

private lemma isIso_to_segSample {F : Type u} [Ring F] {M : ℝ ⥤ ModuleCat.{u} F} {S : Finset ℝ}
    {m : ℕ} (hm : S.card = m) (c : Fin m ↪o ℝ) (hc_eq : c = S.orderEmbOfFin hm)
    (hiso : ∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (M.map (homOfLE h)))
    {k : Fin m} {t : ℝ} (ht_mem : t ∈ Set.IocTop (c k) (segRight c k)) :
    (∀ h : t ≤ segSample c k, IsIso (M.map (homOfLE h))) ∧
    (∀ h : segSample c k ≤ t, IsIso (M.map (homOfLE h))) := by
  have hS : ∀ p ∈ S, ∃ j : Fin m, c j = p := fun p hp ↦ by
    subst hc_eq; rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hm] at hp; exact hp
  constructor <;> intro h <;> refine hiso h fun p hp ↦ ?_ <;> obtain ⟨j, rfl⟩ := hS p hp
  · rcases le_or_gt j k with hjk | hkj
    · exact Or.inl ((c.monotone hjk).trans_lt ht_mem.1)
    · have hk_lt : k.1 + 1 < m := lt_of_le_of_lt hkj j.2
      exact Or.inr (show segSample c k ≤ c j by
        simpa only [segSample, hk_lt, ↓reduceDIte] using
          c.monotone (show (⟨k.1 + 1, hk_lt⟩ : Fin m) ≤ j from Nat.succ_le_of_lt hkj))
  · rcases le_or_gt j k with hjk | hkj
    · exact Or.inl ((c.monotone hjk).trans_lt (segSample_mem c k).1)
    · have hk_lt : k.1 + 1 < m := lt_of_le_of_lt hkj j.2
      have hle_r := ht_mem.2; dsimp only [segRight] at hle_r
      simp only [hk_lt, ↓reduceDIte, WithTop.coe_le_coe] at hle_r
      exact Or.inr (hle_r.trans (c.monotone (show (⟨k.1 + 1, hk_lt⟩ : Fin m) ≤ j from
        Nat.succ_le_of_lt hkj)))

private lemma split_retract_finiteType {F : Type u} [Ring F]
    {T₀ : ℝ} {S : Finset ℝ} {I M : ℝ ⥤ ModuleCat.{u} F}
    (hfin : ∀ t, Module.Finite F (M.obj t)) (hzero : ∀ t ≤ T₀, IsZero (M.obj t))
    (hiso : ∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (M.map (homOfLE h)))
    (ι : I ⟶ M) (π : M ⟶ I) (hιπ : ι ≫ π = 𝟙 I) :
    ∃ M' : ℝ ⥤ ModuleCat.{u} F, (∀ t, Module.Finite F (M'.obj t)) ∧
      (∀ t ≤ T₀, IsZero (M'.obj t)) ∧
      (∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (M'.map (homOfLE h))) ∧
      Nonempty (M ≅ I ⊞ M') := by
  let K (t : ℝ) : Submodule F (M.obj t) := LinearMap.ker (π.app t).hom
  have hK : ∀ {s t : ℝ} (f : s ⟶ t) {x : M.obj s}, x ∈ K s → (M.map f).hom x ∈ K t :=
    fun {_ _} f {x} hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero] using
        congrArg (fun m : M.obj _ ⟶ I.obj _ ↦ m.hom x) (π.naturality f)
  let M' : ℝ ⥤ ModuleCat.{u} F :=
    { obj := fun t ↦ ModuleCat.of F (K t),
      map := fun f ↦ ModuleCat.ofHom (((M.map f).hom).restrict fun _ hx ↦ hK f hx),
      map_id := fun t ↦ ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        change (M.map (𝟙 t)).hom x = x; rw [M.map_id]; rfl,
      map_comp := fun f g ↦ ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        change (M.map (f ≫ g)).hom x = (M.map g).hom ((M.map f).hom x); rw [M.map_comp]; rfl }
  let i₂ : M' ⟶ M :=
    { app := fun t ↦ ModuleCat.ofHom (K t).subtype,
      naturality := fun {_ _} _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  let r₂ : M ⟶ M' :=
    { app := fun t ↦ ModuleCat.ofHom
        { toFun := fun x ↦ ⟨x - (ι.app t).hom ((π.app t).hom x), by
            rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
            simpa only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp,
              LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using
              (congrArg (fun α : I ⟶ I ↦ (α.app t).hom ((π.app t).hom x)) hιπ).symm⟩,
          map_add' := fun _ _ ↦ Subtype.ext <| by simp [map_add]; abel,
          map_smul' := fun _ _ ↦ Subtype.ext <| by simp [map_smul, smul_sub] },
      naturality := fun {s t} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
        have hι := congrArg (fun m : I.obj s ⟶ M.obj t ↦ m.hom ((π.app s).hom x)) (ι.naturality f)
        have hπ := congrArg (fun m : M.obj s ⟶ I.obj t ↦ m.hom x) (π.naturality f)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hι hπ
        change (M.map f).hom x - (ι.app t).hom ((π.app t).hom ((M.map f).hom x)) =
          (M.map f).hom (x - (ι.app s).hom ((π.app s).hom x))
        rw [map_sub, hπ, hι] }
  have hi₂r₂ : i₂ ≫ r₂ = 𝟙 M' := NatTrans.ext <| funext fun t ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      change x - (ι.app t).hom ((π.app t).hom x) = x
      rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  have hιr₂ : ι ≫ r₂ = 0 := NatTrans.ext <| funext fun t ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun y ↦ Subtype.ext <| by
      have hid := congrArg (fun α : I ⟶ I ↦ (α.app t).hom y) hιπ
      simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_id, LinearMap.id_apply] at hid
      change (ι.app t).hom y - (ι.app t).hom ((π.app t).hom ((ι.app t).hom y)) = 0
      rw [hid, sub_self]
  have hi₂π : i₂ ≫ π = 0 := NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun ⟨_, hx⟩ ↦ LinearMap.mem_ker.mp hx
  have htot : π ≫ ι + r₂ ≫ i₂ = 𝟙 M := NatTrans.ext <| funext fun t ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by
      change (ι.app t).hom ((π.app t).hom x) + (x - (ι.app t).hom ((π.app t).hom x)) = x; abel
  have hi₂r₂_app : ∀ t, i₂.app t ≫ r₂.app t = 𝟙 (M'.obj t) := fun t ↦
    congrArg (fun α : M' ⟶ M' ↦ α.app t) hi₂r₂
  refine ⟨M', fun t ↦ by let _ := hfin t; exact Module.Finite.of_surjective (r₂.app t).hom fun y ↦
      ⟨(i₂.app t).hom y, congrArg (fun α : M' ⟶ M' ↦ (α.app t).hom y) hi₂r₂⟩,
    fun t ht ↦ (IsZero.iff_id_eq_zero _).mpr <| by
      rw [← hi₂r₂_app t, (hzero t ht).eq_of_tgt (i₂.app t) 0, Limits.zero_comp],
    fun s t h hpts ↦ by
      have : IsIso (M.map (homOfLE h)) := hiso h hpts
      refine ⟨i₂.app t ≫ inv (M.map (homOfLE h)) ≫ r₂.app s, ?_, ?_⟩
      · rw [← Category.assoc, i₂.naturality, Category.assoc, ← Category.assoc (M.map _),
          IsIso.hom_inv_id, Category.id_comp, hi₂r₂_app s]
      · rw [Category.assoc, Category.assoc, ← r₂.naturality, ← Category.assoc (inv (M.map _)),
          IsIso.inv_hom_id, Category.id_comp, hi₂r₂_app t],
    ⟨{ hom := biprod.lift π r₂, inv := biprod.desc ι i₂,
       hom_inv_id := by rw [biprod.lift_desc, htot],
       inv_hom_id := biprod.hom_ext' _ _
         (biprod.hom_ext _ _ (by simp [biprod.inl_desc_assoc, hιπ])
           (by simp [biprod.inl_desc_assoc, hιr₂]))
         (biprod.hom_ext _ _ (by simp [biprod.inr_desc_assoc, hi₂π])
           (by simp [biprod.inr_desc_assoc, hi₂r₂])) }⟩⟩

private lemma isZero_of_segSample_zero {F : Type u} [Ring F]
    {M : ℝ ⥤ ModuleCat.{u} F} {S : Finset ℝ} {m : ℕ} (hm : S.card = m)
    (c : Fin m ↪o ℝ) (hc_eq : c = S.orderEmbOfFin hm)
    (hiso : ∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (M.map (homOfLE h)))
    {k : Fin m} {t : ℝ} (ht : t ∈ Set.IocTop (c k) (segRight c k))
    (hz : IsZero (M.obj (segSample c k))) : IsZero (M.obj t) := by
  rcases le_total t (segSample c k) with htk | hkt
  · have : IsIso (M.map (homOfLE htk)) := (isIso_to_segSample hm c hc_eq hiso ht).1 htk
    exact hz.of_iso (asIso (M.map (homOfLE htk)))
  · have : IsIso (M.map (homOfLE hkt)) := (isIso_to_segSample hm c hc_eq hiso ht).2 hkt
    exact hz.of_iso (asIso (M.map (homOfLE hkt))).symm

private lemma isZero_of_finrank_zero {F : Type u} [DivisionRing F] {V : ModuleCat.{u} F}
    [Module.Finite F V] (h0 : Module.finrank F V = 0) : IsZero V := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  exact (IsZero.iff_id_eq_zero _).mpr <|
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _

private lemma split_one_bar {F : Type u} [DivisionRing F]
    {T₀ : ℝ} {S : Finset ℝ} {m : ℕ} (hm : S.card = m) (hT₀ : T₀ ∈ S) (hm0 : 0 < m)
    (c : Fin m ↪o ℝ) (hc_eq : c = S.orderEmbOfFin hm) {M : ℝ ⥤ ModuleCat.{u} F}
    (hfin : ∀ t, Module.Finite F (M.obj t)) (hzero : ∀ t ≤ T₀, IsZero (M.obj t))
    (hiso : ∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (M.map (homOfLE h)))
    (hrank : 0 < ∑ k : Fin m, Module.finrank F (M.obj (segSample c k))) :
    ∃ (a : ℝ) (b : WithTop ℝ) (M' : ℝ ⥤ ModuleCat.{u} F), (a : WithTop ℝ) < b ∧
      (∀ t, Module.Finite F (M'.obj t)) ∧ (∀ t ≤ T₀, IsZero (M'.obj t)) ∧
      (∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (M'.map (homOfLE h))) ∧
      Nonempty (M ≅ intervalModule F (Set.IocTop a b) ⊞ M') ∧
      (∑ k, Module.finrank F (M'.obj (segSample c k))) <
        ∑ k, Module.finrank F (M.obj (segSample c k)) := by
  classical
  have hc0 : c ⟨0, hm0⟩ ≤ T₀ := by
    obtain ⟨j, hj⟩ : T₀ ∈ Set.range c := by rw [hc_eq, Finset.range_orderEmbOfFin S hm]; exact hT₀
    simpa [hj] using c.monotone (show (⟨0, hm0⟩ : Fin m) ≤ j from Nat.zero_le _)
  let active := Finset.univ.filter fun k : Fin m ↦ 0 < Module.finrank F (M.obj (segSample c k))
  have hact : active.Nonempty := by
    by_contra! hne; have h0 : (∑ k, Module.finrank F (M.obj (segSample c k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by_contra fun hp ↦ (Finset.not_nonempty_iff_eq_empty.mpr hne)
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hp⟩⟩
    omega
  let p : Fin m := active.min' hact
  have hp_mem : 0 < Module.finrank F (M.obj (segSample c p)) :=
    (Finset.mem_filter.mp (active.min'_mem hact)).2
  have hp_vanish : ∀ t ≤ c p, IsZero (M.obj t) := fun t ht ↦ by
    by_cases ht0 : t ≤ c ⟨0, hm0⟩
    · exact hzero t (ht0.trans hc0)
    · push Not at ht0; obtain ⟨k, hk⟩ := exists_seg_of_gt hm0 c ht0
      have hkp : k < p := lt_of_not_ge fun hpk ↦
        lt_irrefl t (ht.trans_lt ((c.monotone hpk).trans_lt hk.1))
      refine isZero_of_segSample_zero hm c hc_eq hiso hk ?_; let _ := hfin (segSample c k)
      exact isZero_of_finrank_zero (by_contra fun hp ↦ absurd (active.min'_le k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hp⟩)) (not_le_of_gt hkp))
  let surv := Finset.univ.filter fun q : Fin m ↦ ∃ hle : p ≤ q,
    ∃ v : M.obj (segSample c p), (M.map (homOfLE (monotone_segSample c hle))).hom v ≠ 0
  have hsurv : surv.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by
    by_contra! h0; have : Subsingleton (M.obj (segSample c p)) := ⟨fun x y ↦ by
      have hx := h0 x; have hy := h0 y
      rw [Subsingleton.elim (homOfLE (monotone_segSample c (le_refl p))) (𝟙 _), M.map_id] at hx hy
      exact hx.trans hy.symm⟩
    have hfr0 : Module.finrank F (M.obj (segSample c p)) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega⟩⟩
  let q : Fin m := surv.max' hsurv
  obtain ⟨hpq, v₀, hv₀⟩ := (Finset.mem_filter.mp (surv.max'_mem hsurv)).2
  let w₀ := (M.map (homOfLE (monotone_segSample c hpq))).hom v₀
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ : Module.Dual F (M.obj (segSample c q)), φ w₀ ≠ 0 := by
    by_contra! h; exact hv₀ ((Module.forall_dual_apply_eq_zero_iff F w₀).mp h)
  let α : M.obj (segSample c q) →ₗ[F] F :=
    { toFun := fun v ↦ φ₀ v * (φ₀ w₀)⁻¹, map_add' := fun _ _ ↦ by simp [add_mul],
      map_smul' := fun _ _ ↦ by simp [mul_assoc] }
  have hα : α w₀ = 1 := by simp [α, mul_inv_cancel₀ hφ₀]
  let a : ℝ := c p; let b : WithTop ℝ := segRight c q
  have hqb : (c q : WithTop ℝ) < b := by
    dsimp only [b, segRight]; split_ifs with hk
    · exact WithTop.coe_lt_coe.mpr (c.strictMono (Nat.lt_succ_self _))
    · exact WithTop.coe_lt_top _
  have hab : (a : WithTop ℝ) < b := (WithTop.coe_le_coe.mpr (c.monotone hpq)).trans_lt hqb
  let I := intervalModule F (Set.IocTop a b)
  let ιVec (t : ℝ) (ht : t ∈ Set.IocTop a b) : M.obj t :=
    if h : segSample c p ≤ t then (M.map (homOfLE h)).hom v₀ else
      have : IsIso (M.map (homOfLE (le_of_not_ge h))) := (isIso_to_segSample hm c hc_eq hiso
        ⟨ht.1, (WithTop.coe_le_coe.mpr (le_of_not_ge h)).trans (segSample_mem c p).2⟩).1 _
      (inv (M.map (homOfLE (le_of_not_ge h)))).hom v₀
  have hι_to : ∀ {t : ℝ} (ht : t ∈ Set.IocTop a b) (hle : t ≤ segSample c p),
      (M.map (homOfLE hle)).hom (ιVec t ht) = v₀ := fun {t} ht hle ↦ by
    dsimp only [ιVec]; split_ifs with h
    · have heq : segSample c p = t := le_antisymm h hle; subst heq
      rw [Subsingleton.elim (homOfLE hle) (𝟙 _), M.map_id]; rfl
    · have : IsIso (M.map (homOfLE (le_of_not_ge h))) := (isIso_to_segSample hm c hc_eq hiso
        ⟨ht.1, (WithTop.coe_le_coe.mpr hle).trans (segSample_mem c p).2⟩).1 _
      exact congrArg (fun f : M.obj _ ⟶ M.obj _ ↦ f.hom v₀)
        (IsIso.inv_hom_id (M.map (homOfLE (le_of_not_ge h))))
  have hι_step : ∀ {s u : ℝ} (hs : s ∈ Set.IocTop a b) (hps : segSample c p ≤ u) (hsu : s ≤ u),
      (M.map (homOfLE hsu)).hom (ιVec s hs) = (M.map (homOfLE hps)).hom v₀ := by
    intro s _ hs hps hsu
    by_cases hsp : segSample c p ≤ s
    · dsimp only [ιVec]
      simp only [hsp, ↓reduceDIte, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← M.map_comp]
      rw [Subsingleton.elim (homOfLE hsp ≫ homOfLE hsu) (homOfLE hps)]
    · rw [show homOfLE hsu = homOfLE (le_of_not_ge hsp) ≫ homOfLE hps from Subsingleton.elim _ _,
        M.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hι_to hs (le_of_not_ge hsp)]
  have hι_mem : ∀ {s t : ℝ} (hs : s ∈ Set.IocTop a b) (ht : t ∈ Set.IocTop a b) (hst : s ≤ t),
      (M.map (homOfLE hst)).hom (ιVec s hs) = ιVec t ht := fun {s t} hs ht hst ↦ by
    by_cases hpt : segSample c p ≤ t
    · rw [hι_step hs hpt hst]; dsimp only [ιVec]; simp [hpt]
    · have htp := le_of_not_ge hpt
      have : IsIso (M.map (homOfLE htp)) := (isIso_to_segSample hm c hc_eq hiso
        ⟨ht.1, (WithTop.coe_le_coe.mpr htp).trans (segSample_mem c p).2⟩).1 htp
      apply (asIso (M.map (homOfLE htp))).toLinearEquiv.injective
      change (M.map (homOfLE htp)).hom ((M.map (homOfLE hst)).hom (ιVec s hs)) =
        (M.map (homOfLE htp)).hom (ιVec t ht)
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← M.map_comp,
        Subsingleton.elim (homOfLE hst ≫ homOfLE htp) (homOfLE (hst.trans htp)),
        hι_to ht htp, hι_to hs (hst.trans htp)]
  have hι_kill : ∀ {s t : ℝ} (hs : s ∈ Set.IocTop a b) (ht : t ∉ Set.IocTop a b) (hst : s ≤ t),
      (M.map (homOfLE hst)).hom (ιVec s hs) = 0 := fun {s t} hs ht hst ↦ by
    have hbt : b < (t : WithTop ℝ) := by by_contra! htb; exact ht ⟨hs.1.trans_le hst, htb⟩
    have hc0q : c ⟨0, hm0⟩ ≤ c q := c.monotone (show (⟨0, hm0⟩ : Fin m) ≤ q from Nat.zero_le q.1)
    obtain ⟨k, hk_mem⟩ := exists_seg_of_gt hm0 c (WithTop.coe_lt_coe.mp
      ((WithTop.coe_le_coe.mpr hc0q).trans_lt (hqb.trans hbt)))
    have hqk : q < k := lt_of_not_ge fun hkq ↦
      not_lt_of_ge (hk_mem.2.trans (monotone_segRight c hkq)) hbt
    have hkill_k : (M.map (homOfLE (monotone_segSample c (hpq.trans hqk.le)))).hom v₀ = 0 := by
      by_contra hne; exact absurd (surv.le_max' k (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpq.trans hqk.le, v₀, hne⟩)) (not_le_of_gt hqk)
    have hq_lt : q.1 + 1 < m := lt_of_le_of_lt hqk k.2
    have hsk : s ≤ segSample c k := by
      have hs_le := hs.2; dsimp only [b, segRight] at hs_le
      simp only [hq_lt, ↓reduceDIte, WithTop.coe_le_coe] at hs_le
      exact (hs_le.trans (c.monotone (show (⟨q.1 + 1, hq_lt⟩ : Fin m) ≤ k from
        Nat.succ_le_of_lt hqk))).trans (segSample_mem c k).1.le
    have hpk_map : (M.map (homOfLE hsk)).hom (ιVec s hs) = 0 := by
      rw [hι_step hs (monotone_segSample c (hpq.trans hqk.le)) hsk, hkill_k]
    rcases le_total t (segSample c k) with htk | hkt
    · have : IsIso (M.map (homOfLE htk)) := (isIso_to_segSample hm c hc_eq hiso hk_mem).1 htk
      apply (asIso (M.map (homOfLE htk))).toLinearEquiv.injective
      change (M.map (homOfLE htk)).hom ((M.map (homOfLE hst)).hom (ιVec s hs)) =
        (M.map (homOfLE htk)).hom 0
      rw [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← M.map_comp,
        Subsingleton.elim (homOfLE hst ≫ homOfLE htk) (homOfLE hsk), hpk_map]
    · rw [show homOfLE hst = homOfLE hsk ≫ homOfLE hkt from Subsingleton.elim _ _,
        M.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hpk_map, map_zero]
  let ι : I ⟶ M :=
    { app := fun t ↦ if ht : t ∈ Set.IocTop a b then (intervalModuleObjIso F ht).hom ≫
          ModuleCat.ofHom (LinearMap.toSpanSingleton F _ (ιVec t ht)) else 0,
      naturality := fun {s t} f ↦ by
        by_cases hs : s ∈ Set.IocTop a b
        · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ ?_
          simp only [hs, ↓reduceDIte, ModuleCat.hom_comp, LinearMap.comp_apply,
            intervalModuleObjIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
            LinearMap.toSpanSingleton_apply]
          by_cases ht : t ∈ Set.IocTop a b
          · simp only [ht, ↓reduceDIte, ModuleCat.hom_comp, LinearMap.comp_apply,
              ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply]
            change intervalModuleObjLinearEquiv F ht ((intervalModule F _).map f g) • ιVec t ht =
              (M.map f).hom (intervalModuleObjLinearEquiv F hs g • ιVec s hs)
            rw [intervalModuleObjLinearEquiv_map_apply F f hs ht g, map_smul,
              Subsingleton.elim f (homOfLE f.le), hι_mem hs ht f.le]
          · simp only [ht, ↓reduceDIte, ModuleCat.hom_zero, LinearMap.zero_apply]
            change 0 = (M.map f).hom (intervalModuleObjLinearEquiv F hs g • ιVec s hs)
            rw [map_smul, Subsingleton.elim f (homOfLE f.le), hι_kill hs ht f.le, smul_zero]
        · exact (isZero_intervalModule_obj_of_notMem F hs).eq_of_src _ _ }
  have hq_iso : ∀ {t : ℝ} (ht : t ∈ Set.IocTop a b) (hqt : segSample c q ≤ t),
      IsIso (M.map (homOfLE hqt)) := fun {t} ht hqt ↦ by
    by_cases hq_lt : q.1 + 1 < m
    · have hb_le := ht.2; dsimp only [b, segRight] at hb_le
      simp only [hq_lt, ↓reduceDIte, WithTop.coe_le_coe] at hb_le
      have heq : t = segSample c q := le_antisymm (by simpa [segSample, hq_lt] using hb_le) hqt
      subst heq; rw [Subsingleton.elim (homOfLE hqt) (𝟙 _), M.map_id]; infer_instance
    · have hcq : c q < segSample c q := by dsimp only [segSample]; simp [hq_lt]
      exact (isIso_to_segSample hm c hc_eq hiso ⟨hcq.trans_le hqt, ht.2⟩).2 hqt
  let β (t : ℝ) (ht : t ∈ Set.IocTop a b) : M.obj t →ₗ[F] F :=
    if h : t ≤ segSample c q then α.comp (M.map (homOfLE h)).hom else
      have : IsIso (M.map (homOfLE (le_of_not_ge h))) := hq_iso ht (le_of_not_ge h)
      α.comp (inv (M.map (homOfLE (le_of_not_ge h)))).hom
  have hβ_nat : ∀ {s t : ℝ} (hs : s ∈ Set.IocTop a b) (ht : t ∈ Set.IocTop a b)
      (hst : s ≤ t) (x : M.obj s), β t ht ((M.map (homOfLE hst)).hom x) = β s hs x := by
    intro s t hs ht hst x; by_cases htq : t ≤ segSample c q
    · have hsq := hst.trans htq; dsimp only [β]
      simp only [htq, hsq, ↓reduceDIte, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply ((M.map (homOfLE htq)).hom), ← ModuleCat.hom_comp,
        ← M.map_comp, Subsingleton.elim (homOfLE hst ≫ homOfLE htq) (homOfLE hsq)]
    · have hqt := le_of_not_ge htq; have : IsIso (M.map (homOfLE hqt)) := hq_iso ht hqt
      by_cases hsq : s ≤ segSample c q
      · dsimp only [β]; simp only [htq, hsq, ↓reduceDIte, LinearMap.comp_apply]
        rw [show homOfLE hst = homOfLE hsq ≫ homOfLE hqt from Subsingleton.elim _ _,
          M.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        exact congrArg α <| congrArg (fun f : M.obj _ ⟶ M.obj _ ↦
          f.hom ((M.map (homOfLE hsq)).hom x)) (IsIso.hom_inv_id (M.map (homOfLE hqt)))
      · have hqs := le_of_not_ge hsq; have : IsIso (M.map (homOfLE hqs)) := hq_iso hs hqs
        dsimp only [β]; simp only [htq, hsq, ↓reduceDIte, LinearMap.comp_apply]
        have hcomp : M.map (homOfLE hst) ≫ inv (M.map (homOfLE hqt)) =
            inv (M.map (homOfLE hqs)) := by
          rw [IsIso.comp_inv_eq, show homOfLE hqt = homOfLE hqs ≫ homOfLE hst from
            Subsingleton.elim _ _, M.map_comp, IsIso.inv_hom_id_assoc]
        exact congrArg (fun f : M.obj s ⟶ M.obj (segSample c q) ↦ α (f.hom x)) hcomp
  have hβ_one : ∀ {t : ℝ} (ht : t ∈ Set.IocTop a b), β t ht (ιVec t ht) = 1 := fun {t} ht ↦ by
    by_cases htq : t ≤ segSample c q
    · dsimp only [β]; simp only [htq, ↓reduceDIte, LinearMap.comp_apply]
      change α ((M.map (homOfLE htq)).hom (ιVec t ht)) = 1
      rw [hι_step ht (monotone_segSample c hpq) htq]; exact hα
    · have hqt := le_of_not_ge htq; have : IsIso (M.map (homOfLE hqt)) := hq_iso ht hqt
      dsimp only [β]; simp only [htq, ↓reduceDIte, LinearMap.comp_apply]
      have hι_eq : ιVec t ht = (M.map (homOfLE hqt)).hom w₀ := by
        have hstep := hι_step ht ((monotone_segSample c hpq).trans hqt) (le_refl t)
        rw [Subsingleton.elim (homOfLE (le_refl t)) (𝟙 t), M.map_id] at hstep
        refine hstep.trans ?_
        rw [show homOfLE ((monotone_segSample c hpq).trans hqt) =
          homOfLE (monotone_segSample c hpq) ≫ homOfLE hqt from Subsingleton.elim _ _,
          M.map_comp]
        rfl
      rw [hι_eq]
      exact (congrArg α <| congrArg (fun f : M.obj _ ⟶ M.obj _ ↦ f.hom w₀)
        (IsIso.hom_inv_id (M.map (homOfLE hqt)))).trans hα
  let π : M ⟶ I :=
    { app := fun t ↦ if ht : t ∈ Set.IocTop a b then
        ModuleCat.ofHom (β t ht) ≫ (intervalModuleObjIso F ht).inv else 0,
      naturality := fun {s t} f ↦ by
        by_cases ht : t ∈ Set.IocTop a b
        · by_cases hs : s ∈ Set.IocTop a b
          · refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
              (intervalModuleObjLinearEquiv F ht).injective ?_
            simp only [hs, ht, ↓reduceDIte, ModuleCat.hom_comp, LinearMap.comp_apply,
              ModuleCat.hom_ofHom, intervalModuleObjIso_inv]
            change intervalModuleObjLinearEquiv F ht
              ((intervalModuleObjLinearEquiv F ht).symm (β t ht ((M.map f).hom x))) =
              intervalModuleObjLinearEquiv F ht ((intervalModule F _).map f
                ((intervalModuleObjLinearEquiv F hs).symm (β s hs x)))
            rw [LinearEquiv.apply_symm_apply, intervalModuleObjLinearEquiv_map_apply F f hs ht,
              LinearEquiv.apply_symm_apply]; exact hβ_nat hs ht f.le x
          · exact (hp_vanish s (by by_contra! has; exact hs ⟨has,
              (WithTop.coe_le_coe.mpr f.le).trans ht.2⟩)).eq_of_src _ _
        · exact (isZero_intervalModule_obj_of_notMem F ht).eq_of_tgt _ _ }
  have hιπ : ι ≫ π = 𝟙 I := NatTrans.ext <| funext fun t ↦ by
    by_cases ht : t ∈ Set.IocTop a b
    · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦
        (intervalModuleObjLinearEquiv F ht).injective ?_
      simp only [NatTrans.comp_app, NatTrans.id_app, ι, π, ht, ↓reduceDIte, Category.assoc,
        ModuleCat.hom_comp, LinearMap.comp_apply, intervalModuleObjIso_hom, ModuleCat.hom_ofHom,
        intervalModuleObjIso_inv, LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply,
        map_smul, LinearEquiv.apply_symm_apply, ModuleCat.hom_id, LinearMap.id_apply, smul_eq_mul]
      rw [hβ_one ht, mul_one]
    · exact (isZero_intervalModule_obj_of_notMem F ht).eq_of_src _ _
  obtain ⟨M', hfin', hzero', hiso', ⟨e⟩⟩ := split_retract_finiteType hfin hzero hiso ι π hιπ
  have hsplit_rk : ∀ k : Fin m, Module.finrank F (M.obj (segSample c k)) =
      Module.finrank F (I.obj (segSample c k)) + Module.finrank F (M'.obj (segSample c k)) := by
    intro k; let _ := hfin' (segSample c k)
    rw [((e.app (segSample c k)).toLinearEquiv.trans
      (biprodObjLinearEquiv I M' (segSample c k))).finrank_eq, Module.finrank_prod]
  have hrank' : (∑ k, Module.finrank F (M'.obj (segSample c k))) <
      ∑ k, Module.finrank F (M.obj (segSample c k)) :=
    Finset.sum_lt_sum (fun k _ ↦ by rw [hsplit_rk k]; omega) ⟨p, Finset.mem_univ p, by
      have hpI : segSample c p ∈ Set.IocTop a b :=
        ⟨(segSample_mem c p).1, (segSample_mem c p).2.trans (monotone_segRight c hpq)⟩
      have h1 : Module.finrank F (I.obj (segSample c p)) = 1 := by
        rw [(intervalModuleObjLinearEquiv F hpI).finrank_eq, Module.finrank_self]
      rw [hsplit_rk p, h1]; omega⟩
  exact ⟨a, b, M', hab, hfin', hzero', hiso', ⟨e⟩, hrank'⟩

/-- **Gabriel $A_N$ decomposition for 1-parameter finite-type persistence modules**: over any
division ring `F`, every finite-type diagram `M : ℝ ⥤ ModuleCat.{u} F` is naturally isomorphic
to a finite direct sum `∐ fun k : Fin r ↦ intervalModule F (Set.IocTop (D k).1 (D k).2)` of
interval modules with `(D k).1 < (D k).2`. -/
theorem exists_iso_directSum_IocTop_of_isFiniteTypeDiagram
    {F : Type u} [DivisionRing F] {M : ℝ ⥤ ModuleCat.{u} F} (hM : IsFiniteTypeDiagram M) :
    ∃ (r : ℕ) (D : Fin r → ℝ × WithTop ℝ),
      (∀ k : Fin r, ((D k).1 : WithTop ℝ) < (D k).2) ∧
      Nonempty (M ≅ ∐ fun k : Fin r ↦ intervalModule F (Set.IocTop (D k).1 (D k).2)) := by
  classical
  rcases hM with ⟨hfin, T₀, pts, hzero, hiso⟩
  let S : Finset ℝ := insert T₀ pts; have hT₀ : T₀ ∈ S := Finset.mem_insert_self T₀ pts
  have hm0 : 0 < S.card := Finset.card_pos.mpr ⟨T₀, hT₀⟩
  let c : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hc0 : c ⟨0, hm0⟩ ≤ T₀ := by
    obtain ⟨j, hj⟩ : T₀ ∈ Set.range c := by rw [Finset.range_orderEmbOfFin S rfl]; exact hT₀
    simpa [hj] using c.monotone (show (⟨0, hm0⟩ : Fin S.card) ≤ j from Nat.zero_le _)
  have hisoS : ∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (M.map (homOfLE h)) :=
    fun s t h hpts ↦ hiso h fun p hp ↦ hpts p (Finset.mem_insert_of_mem hp)
  have hrec : ∀ (n : ℕ) (N : ℝ ⥤ ModuleCat.{u} F),
      (∀ t, Module.Finite F (N.obj t)) → (∀ t ≤ T₀, IsZero (N.obj t)) →
      (∀ ⦃s t : ℝ⦄ (h : s ≤ t), (∀ p ∈ S, p < s ∨ t ≤ p) → IsIso (N.map (homOfLE h))) →
      (∑ k : Fin S.card, Module.finrank F (N.obj (segSample c k))) ≤ n →
      ∃ (r : ℕ) (D : Fin r → ℝ × WithTop ℝ), (∀ k : Fin r, ((D k).1 : WithTop ℝ) < (D k).2) ∧
        Nonempty (N ≅ ∐ fun k : Fin r ↦ intervalModule F (Set.IocTop (D k).1 (D k).2)) := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro N hfinN hzeroN hisoN hle
      by_cases hr0 : (∑ k : Fin S.card, Module.finrank F (N.obj (segSample c k))) = 0
      · refine ⟨0, Fin.elim0, fun k ↦ k.elim0,
          ⟨((Functor.isZero_iff N).mpr fun t ↦ ?_).isoZero.trans (coprodFinZeroIso _).symm⟩⟩
        by_cases ht0 : t ≤ c ⟨0, hm0⟩
        · exact hzeroN t (ht0.trans hc0)
        · push Not at ht0; obtain ⟨k, hk⟩ := exists_seg_of_gt hm0 c ht0
          let _ := hfinN (segSample c k)
          exact isZero_of_segSample_zero rfl c rfl hisoN hk
            (isZero_of_finrank_zero ((Finset.sum_eq_zero_iff.mp hr0) k (Finset.mem_univ k)))
      · obtain ⟨a, b, N', hab, hfin', hzero', hiso', ⟨eN⟩, hdrop⟩ :=
          split_one_bar rfl hT₀ hm0 c rfl hfinN hzeroN hisoN (Nat.pos_of_ne_zero hr0)
        obtain ⟨r, D, hD, ⟨eN'⟩⟩ := ih _ (lt_of_lt_of_le hdrop hle) N' hfin' hzero' hiso' le_rfl
        let D' : Fin (r + 1) → ℝ × WithTop ℝ := Fin.cases (a, b) D
        refine ⟨r + 1, D', Fin.cases hab hD, ⟨eN.trans ((biprod.mapIso (Iso.refl _) eN').trans
          (coprodFinSuccIso (fun k : Fin (r + 1) ↦
            intervalModule F (Set.IocTop (D' k).1 (D' k).2))).symm)⟩⟩
  exact hrec _ M hfin hzero hisoS le_rfl

end FiniteTypeAndGabriel

end CategoryTheory

end
