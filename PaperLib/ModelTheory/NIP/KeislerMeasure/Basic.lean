module

public import PaperLib.ModelTheory.Classification.Nip
public import PaperLib.ModelTheory.NIP.KeislerMeasure.DefinableAlgebra
public import PaperLib.Order.BooleanAlgebra.Charges

import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
import PaperLib.Order.BooleanAlgebra.ChargeProduct

/-!
# Keisler Measures: Charge Calculus, Restrictions, Projections, Supports, and Separated Amalgams

This module develops the foundational algebraic and model-theoretic API for Keisler measures
`FirstOrder.Language.KeislerMeasure L A α` on the Boolean algebra `L.DefinableSet A α`:

1. **Equivalence with Probability Charges** (`PaperLib.FirstOrder.Language.KeislerMeasure.toCharge`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.ofCharge`): bridges `L.KeislerMeasure A α` with
   `BooleanAlgebra.Charge (L.DefinableSet A α)` satisfying `IsProb`, transferring
   inclusion–exclusion, subadditivity, set-difference, finite disjoint additivity, basis uniqueness
   (`PaperLib.FirstOrder.Language.KeislerMeasure.eq_of_eq_on_basis`), and the Bhaskara Rao–Bhaskara
   Rao extension theorems.
2. **Pullbacks, Restrictions, and Coordinate Projections**
   (`PaperLib.FirstOrder.Language.KeislerMeasure.comap`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.restrict`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.relabel`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.projLeft`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.projRight`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.swap`): functorial restriction `μ|_B` (`B ⊆ A`) and
   coordinate marginals `π_x`, `π_y` on `L.KeislerMeasure A (α ⊕ β)`, commuting with restriction,
   together with `ω (DefinableSet.cylLeft β D ⊓ S) = ω S` when `projLeft ω D = 1` and
   `ω S ≤ projLeft ω (DefinableSet.existsRight S)`.
3. **Convex Combinations, Localizations, Pushforwards, and Automorphism Actions**
   (`PaperLib.FirstOrder.Language.KeislerMeasure.convexComb`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.localize`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.pushforward`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.diag`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.autPushforward`): convex combinations `r μ + s ν`,
   conditioning `μ_{[C]}` on a definable set `C` of positive measure, pushforward `f(μ)` along any
   definable map, diagonal measure `Δ_{xy}(μ)`, and automorphism pushforward `σ_*(ω)`.
4. **Dirac Type Measures and Supports** (`PaperLib.FirstOrder.Language.KeislerMeasure.diracType`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.support`): the Stone-space Dirac measure `δ_p` of a
   complete type `p` and the support
   `supp(μ) := {p | ∀ D, DefinableSet.memCompleteType D p → 0 < μ D}`, proved nonempty and compact
   closed, with disjoint-support clopen separation:
   `PaperLib.FirstOrder.Language.KeislerMeasure.exists_separating_definableSet_of_disjoint_support`.
5. **Separated Amalgams** (`PaperLib.FirstOrder.Language.KeislerMeasure.IsSeparatedAmalgam`):
   product factorization
   `λ (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) = π_x(λ)(D) * π_y(λ)(E)`,
   equivalent characterization via marginal measures, existence of separated amalgams
   (`PaperLib.FirstOrder.Language.KeislerMeasure.exists_separatedAmalgam`), and automatic
   separatedness when one marginal is a Dirac type measure `δ_p`.

## Main definitions

- `PaperLib.FirstOrder.Language.KeislerMeasure.toCharge`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.ofCharge`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.comap`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.restrict`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.relabel`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.projLeft`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.projRight`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.swap`
- `PaperLib.FirstOrder.Language.KeislerMeasure.convexComb`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.localize`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.pushforward`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.diag`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.autPushforward`
- `PaperLib.FirstOrder.Language.KeislerMeasure.diracType`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.support`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsSeparatedAmalgam`

## Main results

- `PaperLib.FirstOrder.Language.KeislerMeasure.eq_of_eq_on_basis`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.support_nonempty`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isClosed_support`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isCompact_support`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.exists_separating_definableSet_of_disjoint_support`
- `PaperLib.FirstOrder.Language.KeislerMeasure.isSeparatedAmalgam_iff_exists_mul`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.exists_separatedAmalgam`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isSeparatedAmalgam_of_projLeft_eq_diracType`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isSeparatedAmalgam_of_projRight_eq_diracType`

## References

- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University Press,
  2015, doi:10.1017/CBO9781107415133.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges: A Study of Finitely Additive
  Measures*, Pure and Applied Mathematics, Academic Press, 1983,
  doi:10.1016/S0079-8169(09)X6004-6.
- E. Hrushovski, Y. Peterzil, and A. Pillay, *Groups, measures, and the NIP*, J. Amer. Math. Soc.
  **21** (2008), doi:10.1090/S0894-0347-07-00558-9.
- H. J. Keisler, *Measures and forking*, Ann. Pure Appl. Logic (1987),
  doi:10.1016/0168-0072(87)90069-8.
-/

public section

universe u v u' v' w w' u₁ u₂ u₃

open FirstOrder FirstOrder.Language Set
open PaperLib.FirstOrder.Language
open scoped PaperLib.FirstOrder

namespace PaperLib.FirstOrder.Language

namespace KeislerMeasure

/-! ### 1. Charge Bridge and Algebraic Operations -/

section ChargeBridge

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {A B : Set M} {α : Type u₁} {β : Type u₂} {γ : Type u₃}

/-- Views a Keisler measure `μ : L.KeislerMeasure A α` as a `BooleanAlgebra.Charge` on
`L.DefinableSet A α`. -/
def toCharge (μ : L.KeislerMeasure A α) : BooleanAlgebra.Charge (L.DefinableSet A α) where
  toFun := μ.toFun
  map_bot' := μ.map_bot'
  nonneg' := μ.nonneg'
  map_sup_disjoint' := μ.map_sup_disjoint'

/-- Definitional equality for `KeislerMeasure.toCharge`. -/
theorem toCharge_def (μ : L.KeislerMeasure A α) : (toCharge μ).toFun = μ.toFun := by rfl

/-- Evaluation of `KeislerMeasure.toCharge`. -/
@[simp, grind =]
theorem toCharge_apply (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) :
    toCharge μ D = μ D := by rfl

/-- `toCharge μ` is a probability charge. -/
theorem toCharge_isProb (μ : L.KeislerMeasure A α) : (toCharge μ).IsProb := by exact μ.map_top

/-- Constructs a Keisler measure from a probability charge on `L.DefinableSet A α`. -/
def ofCharge (μ : BooleanAlgebra.Charge (L.DefinableSet A α)) (hμ : μ.IsProb) :
    L.KeislerMeasure A α where
  toFun := μ.toFun
  map_bot' := μ.map_bot'
  map_top' := hμ
  nonneg' := μ.nonneg'
  map_sup_disjoint' := μ.map_sup_disjoint'

/-- Evaluation of `KeislerMeasure.ofCharge`. -/
@[simp, grind =]
theorem ofCharge_apply (μ : BooleanAlgebra.Charge (L.DefinableSet A α)) (hμ : μ.IsProb)
    (D : L.DefinableSet A α) : ofCharge μ hμ D = μ D := by rfl

/-- Values of a Keisler measure lie in `[0, 1]`. -/
theorem apply_mem_Icc (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) :
    μ D ∈ Set.Icc (0 : ℝ) 1 :=
  (toCharge_isProb μ).apply_mem_Icc D

/-- Inclusion–exclusion identity: `μ (D ⊔ E) + μ (D ⊓ E) = μ D + μ E`. -/
theorem map_sup_add_map_inf (μ : L.KeislerMeasure A α) (D E : L.DefinableSet A α) :
    μ (D ⊔ E) + μ (D ⊓ E) = μ D + μ E :=
  (toCharge μ).map_sup_add_map_inf D E

/-- Subadditivity: `μ (D ⊔ E) ≤ μ D + μ E`. -/
theorem map_sup_le (μ : L.KeislerMeasure A α) (D E : L.DefinableSet A α) :
    μ (D ⊔ E) ≤ μ D + μ E :=
  (toCharge μ).map_sup_le D E

/-- Set-difference identity: `μ (D \ E) = μ D - μ (D ⊓ E)`. -/
theorem map_sdiff (μ : L.KeislerMeasure A α) (D E : L.DefinableSet A α) :
    μ (D \ E) = μ D - μ (D ⊓ E) :=
  (toCharge μ).map_sdiff D E

/-- Partition identity: `μ (D ⊓ E) + μ (D ⊓ Eᶜ) = μ D`. -/
theorem map_inf_add_map_inf_compl (μ : L.KeislerMeasure A α) (D E : L.DefinableSet A α) :
    μ (D ⊓ E) + μ (D ⊓ Eᶜ) = μ D := by
  have h := (toCharge μ).map_inf_add_map_sdiff D E
  rw [_root_.sdiff_eq] at h
  exact h

/-- If `μ E = 1`, then `μ (D ⊓ E) = μ D`. -/
theorem map_inf_of_eq_one (μ : L.KeislerMeasure A α) {D E : L.DefinableSet A α} (hE : μ E = 1) :
    μ (D ⊓ E) = μ D :=
  (toCharge μ).map_inf_of_eq_top (hE.trans μ.map_top.symm)

/-- If `μ E = 0`, then `μ (D ⊓ E) = 0`. -/
theorem map_inf_of_eq_zero (μ : L.KeislerMeasure A α) {D E : L.DefinableSet A α} (hE : μ E = 0) :
    μ (D ⊓ E) = 0 :=
  le_antisymm ((μ.mono inf_le_right).trans_eq hE) (μ.apply_nonneg _)

/-- Finite disjoint additivity of a Keisler measure. -/
theorem map_finset_sup_disjoint' {ι : Type*} (μ : L.KeislerMeasure A α) (s : Finset ι)
    (g : ι → L.DefinableSet A α) (hdisj : (s : Set ι).PairwiseDisjoint g) :
    μ (s.sup g) = ∑ i ∈ s, μ (g i) :=
  (toCharge μ).map_finset_sup_disjoint s g hdisj

/-- Finite subadditivity of a Keisler measure. -/
theorem map_finset_sup_le {ι : Type*} (μ : L.KeislerMeasure A α) (s : Finset ι)
    (g : ι → L.DefinableSet A α) : μ (s.sup g) ≤ ∑ i ∈ s, μ (g i) :=
  (toCharge μ).map_finset_sup_le s g

/-- **Basis Uniqueness for Keisler Measures**: if `ℬ ⊆ L.DefinableSet A α` is closed under binary
intersections and generates every definable set by finite unions, then two Keisler measures
agreeing on `ℬ` are equal. -/
theorem eq_of_eq_on_basis {μ ν : L.KeislerMeasure A α} {ℬ : Set (L.DefinableSet A α)}
    (hinf : ∀ D ∈ ℬ, ∀ E ∈ ℬ, D ⊓ E ∈ ℬ)
    (hgen : ∀ D : L.DefinableSet A α, ∃ s : Finset (L.DefinableSet A α),
      (s : Set (L.DefinableSet A α)) ⊆ ℬ ∧ s.sup id = D)
    (heq : ∀ D ∈ ℬ, μ D = ν D) : μ = ν := by
  have h := BooleanAlgebra.Charge.eq_of_eq_on_basis (μ := toCharge μ) (ν := toCharge ν)
    hinf hgen heq
  exact FirstOrder.Language.KeislerMeasure.ext fun D ↦
    congrArg (fun c : BooleanAlgebra.Charge (L.DefinableSet A α) ↦ c D) h

/-- Pullback of a Keisler measure along any bounded lattice homomorphism between definable-set
algebras. -/
noncomputable def comap {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N] {C : Set N}
    {δ : Type u₃} (f : BoundedLatticeHom (L'.DefinableSet C δ) (L.DefinableSet A α))
    (μ : L.KeislerMeasure A α) : L'.KeislerMeasure C δ :=
  ofCharge ((toCharge μ).comap f) ((toCharge_isProb μ).comap f)

/-- Evaluation of `KeislerMeasure.comap`. -/
@[simp, grind =]
theorem comap_apply {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N] {C : Set N}
    {δ : Type u₃} (f : BoundedLatticeHom (L'.DefinableSet C δ) (L.DefinableSet A α))
    (μ : L.KeislerMeasure A α) (D : L'.DefinableSet C δ) :
    comap f μ D = μ (f D) := by rfl

/-- Restriction `μ|_B` of a Keisler measure `μ : L.KeislerMeasure A α` to a subset `B ⊆ A`. -/
noncomputable def restrict (hBA : B ⊆ A) (μ : L.KeislerMeasure A α) : L.KeislerMeasure B α :=
  comap (DefinableSet.monoHom hBA) μ

/-- Definitional equality for `KeislerMeasure.restrict`. -/
theorem restrict_def (hBA : B ⊆ A) (μ : L.KeislerMeasure A α) :
    restrict hBA μ = comap (DefinableSet.monoHom hBA) μ := by rfl

/-- Evaluation of `KeislerMeasure.restrict`. -/
@[simp, grind =]
theorem restrict_apply (hBA : B ⊆ A) (μ : L.KeislerMeasure A α) (D : L.DefinableSet B α) :
    restrict hBA μ D = μ (DefinableSet.mono hBA D) := by
  simp [restrict]

/-- Transitivity of restriction: `(μ|_B)|_C = μ|_C`. -/
@[simp]
theorem restrict_restrict {C : Set M} (hCB : C ⊆ B) (hBA : B ⊆ A) (μ : L.KeislerMeasure A α) :
    restrict hCB (restrict hBA μ) = restrict (hCB.trans hBA) μ := by
  ext D; simp; rfl

/-- Restriction along `Subset.rfl` is the identity. -/
@[simp]
theorem restrict_refl (μ : L.KeislerMeasure A α) : restrict Subset.rfl μ = μ := by
  ext D; simp; rfl

/-- Variable-reindexing marginal of a Keisler measure along `f : α → β`. -/
noncomputable def relabel (f : α → β) (μ : L.KeislerMeasure A β) : L.KeislerMeasure A α :=
  comap (DefinableSet.relabelHom f) μ

/-- Evaluation of `KeislerMeasure.relabel`. -/
@[simp, grind =]
theorem relabel_apply (f : α → β) (μ : L.KeislerMeasure A β) (D : L.DefinableSet A α) :
    relabel f μ D = μ (DefinableSet.relabel f D) := by
  simp [relabel]

/-- Left coordinate projection `π_x : 𝔐_{xy}(A) → 𝔐_x(A)`. -/
noncomputable def projLeft (ω : L.KeislerMeasure A (α ⊕ β)) : L.KeislerMeasure A α :=
  comap (DefinableSet.cylLeftHom A α β) ω

/-- Definitional equality for `KeislerMeasure.projLeft`. -/
theorem projLeft_def (ω : L.KeislerMeasure A (α ⊕ β)) :
    projLeft ω = comap (DefinableSet.cylLeftHom A α β) ω := by rfl

/-- Evaluation of `KeislerMeasure.projLeft`. -/
@[simp, grind =]
theorem projLeft_apply (ω : L.KeislerMeasure A (α ⊕ β)) (D : L.DefinableSet A α) :
    projLeft ω D = ω (DefinableSet.cylLeft β D) := by
  simp [projLeft]

/-- Right coordinate projection `π_y : 𝔐_{xy}(A) → 𝔐_y(A)`. -/
noncomputable def projRight (ω : L.KeislerMeasure A (α ⊕ β)) : L.KeislerMeasure A β :=
  comap (DefinableSet.cylRightHom A α β) ω

/-- Definitional equality for `KeislerMeasure.projRight`. -/
theorem projRight_def (ω : L.KeislerMeasure A (α ⊕ β)) :
    projRight ω = comap (DefinableSet.cylRightHom A α β) ω := by rfl

/-- Evaluation of `KeislerMeasure.projRight`. -/
@[simp, grind =]
theorem projRight_apply (ω : L.KeislerMeasure A (α ⊕ β)) (E : L.DefinableSet A β) :
    projRight ω E = ω (DefinableSet.cylRight α E) := by
  simp [projRight]

/-- Coordinate-swap measure on `β ⊕ α` from a measure on `α ⊕ β`. -/
noncomputable def swap (ω : L.KeislerMeasure A (α ⊕ β)) : L.KeislerMeasure A (β ⊕ α) :=
  relabel Sum.swap ω

/-- Evaluation of `KeislerMeasure.swap`. -/
@[simp, grind =]
theorem swap_apply (ω : L.KeislerMeasure A (α ⊕ β)) (S : L.DefinableSet A (β ⊕ α)) :
    swap ω S = ω (DefinableSet.relabel Sum.swap S) := by
  simp [swap]

/-- `projLeft` of `swap` is `projRight`. -/
@[simp]
theorem projLeft_swap (ω : L.KeislerMeasure A (α ⊕ β)) : projLeft (swap ω) = projRight ω := by
  ext E; simp; rfl

/-- `projRight` of `swap` is `projLeft`. -/
@[simp]
theorem projRight_swap (ω : L.KeislerMeasure A (α ⊕ β)) : projRight (swap ω) = projLeft ω := by
  ext D; simp; rfl

/-- `swap` is involutive. -/
@[simp]
theorem swap_swap (ω : L.KeislerMeasure A (α ⊕ β)) : swap (swap ω) = ω := by
  ext S
  rw [swap_apply, swap_apply]
  congr 1; ext w
  simp only [DefinableSet.mem_relabel_iff]
  rw [show (w ∘ Sum.swap) ∘ Sum.swap = w by ext (i | j) <;> rfl]

/-- Restriction and `projLeft` commute: `π_x(ω|_B) = (π_x ω)|_B`. -/
@[simp]
theorem projLeft_restrict (hBA : B ⊆ A) (ω : L.KeislerMeasure A (α ⊕ β)) :
    projLeft (restrict hBA ω) = restrict hBA (projLeft ω) := by
  ext D; simp; rfl

/-- Restriction and `projRight` commute: `π_y(ω|_B) = (π_y ω)|_B`. -/
@[simp]
theorem projRight_restrict (hBA : B ⊆ A) (ω : L.KeislerMeasure A (α ⊕ β)) :
    projRight (restrict hBA ω) = restrict hBA (projRight ω) := by
  ext E; simp; rfl

/-- Restriction and `swap` commute. -/
@[simp]
theorem swap_restrict (hBA : B ⊆ A) (ω : L.KeislerMeasure A (α ⊕ β)) :
    swap (restrict hBA ω) = restrict hBA (swap ω) := by
  ext S; simp; rfl

/-- If `π_x(ω)(D) = 1`, then `ω (DefinableSet.cylLeft β D ⊓ S) = ω S`. -/
theorem map_cylLeft_inf_of_projLeft_eq_one (ω : L.KeislerMeasure A (α ⊕ β))
    {D : L.DefinableSet A α} (hD : projLeft ω D = 1) (S : L.DefinableSet A (α ⊕ β)) :
    ω (DefinableSet.cylLeft β D ⊓ S) = ω S := by
  rw [inf_comm]
  exact map_inf_of_eq_one ω (by simpa [projLeft_apply] using hD)

/-- If `π_y(ω)(E) = 1`, then `ω (DefinableSet.cylRight α E ⊓ S) = ω S`. -/
theorem map_cylRight_inf_of_projRight_eq_one (ω : L.KeislerMeasure A (α ⊕ β))
    {E : L.DefinableSet A β} (hE : projRight ω E = 1) (S : L.DefinableSet A (α ⊕ β)) :
    ω (DefinableSet.cylRight α E ⊓ S) = ω S := by
  rw [inf_comm]
  exact map_inf_of_eq_one ω (by simpa [projRight_apply] using hE)

/-- Existential projection bound: `ω S ≤ π_x(ω)(∃ y, S(x, y))`. -/
theorem le_projLeft_existsRight [Finite β] (ω : L.KeislerMeasure A (α ⊕ β))
    (S : L.DefinableSet A (α ⊕ β)) : ω S ≤ projLeft ω (DefinableSet.existsRight S) := by
  rw [projLeft_apply]
  exact ω.mono (DefinableSet.le_cylLeft_existsRight S)

/-- Existential projection bound: `ω S ≤ π_y(ω)(∃ x, S(x, y))`. -/
theorem le_projRight_existsLeft [Finite α] (ω : L.KeislerMeasure A (α ⊕ β))
    (S : L.DefinableSet A (α ⊕ β)) : ω S ≤ projRight ω (DefinableSet.existsLeft S) := by
  rw [projRight_apply]
  exact ω.mono (DefinableSet.le_cylRight_existsLeft S)

/-- Convex combination `r μ + s ν` of two Keisler measures (`0 ≤ r`, `0 ≤ s`, `r + s = 1`). -/
noncomputable def convexComb (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1)
    (μ ν : L.KeislerMeasure A α) : L.KeislerMeasure A α :=
  ofCharge (BooleanAlgebra.Charge.comb r s hr hs (toCharge μ) (toCharge ν))
    (BooleanAlgebra.Charge.IsProb.comb hr hs hrs (toCharge_isProb μ) (toCharge_isProb ν))

/-- Evaluation of `KeislerMeasure.convexComb`. -/
@[simp, grind =]
theorem convexComb_apply (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1)
    (μ ν : L.KeislerMeasure A α) (D : L.DefinableSet A α) :
    convexComb r s hr hs hrs μ ν D = r * μ D + s * ν D := by rfl

/-- `restrict` preserves convex combinations. -/
theorem restrict_convexComb (hBA : B ⊆ A) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1)
    (μ ν : L.KeislerMeasure A α) :
    restrict hBA (convexComb r s hr hs hrs μ ν) =
      convexComb r s hr hs hrs (restrict hBA μ) (restrict hBA ν) := by
  ext D; simp

/-- `projLeft` preserves convex combinations. -/
theorem projLeft_convexComb (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1)
    (ω₁ ω₂ : L.KeislerMeasure A (α ⊕ β)) :
    projLeft (convexComb r s hr hs hrs ω₁ ω₂) =
      convexComb r s hr hs hrs (projLeft ω₁) (projLeft ω₂) := by
  ext D; simp

/-- `projRight` preserves convex combinations. -/
theorem projRight_convexComb (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1)
    (ω₁ ω₂ : L.KeislerMeasure A (α ⊕ β)) :
    projRight (convexComb r s hr hs hrs ω₁ ω₂) =
      convexComb r s hr hs hrs (projRight ω₁) (projRight ω₂) := by
  ext E; simp

/-- Localization (conditioning) `μ_{[C]}` of a Keisler measure to a definable set `C` with
`0 < μ C`. -/
noncomputable def localize (μ : L.KeislerMeasure A α) (C : L.DefinableSet A α) (hC : 0 < μ C) :
    L.KeislerMeasure A α :=
  ofCharge ((toCharge μ).localize C hC) ((toCharge μ).localize_isProb C hC)

/-- Evaluation of `KeislerMeasure.localize`. -/
@[simp, grind =]
theorem localize_apply (μ : L.KeislerMeasure A α) (C : L.DefinableSet A α) (hC : 0 < μ C)
    (D : L.DefinableSet A α) : localize μ C hC D = μ (D ⊓ C) / μ C := by rfl

/-- `μ_{[C]} C = 1`. -/
theorem localize_self (μ : L.KeislerMeasure A α) (C : L.DefinableSet A α) (hC : 0 < μ C) :
    localize μ C hC C = 1 := by
  rw [localize_apply, inf_idem, div_self hC.ne']

/-- `μ_{[C]} Cᶜ = 0`. -/
theorem localize_compl (μ : L.KeislerMeasure A α) (C : L.DefinableSet A α) (hC : 0 < μ C) :
    localize μ C hC Cᶜ = 0 := by
  rw [localize_apply, compl_inf_eq_bot, μ.map_bot, zero_div]

/-- Convex decomposition of `μ` into its localizations on `C` and `Cᶜ`. -/
theorem convexComb_localize (μ : L.KeislerMeasure A α) (C : L.DefinableSet A α)
    (hC0 : 0 < μ C) (hC1 : μ C < 1) :
    convexComb (μ C) (μ Cᶜ) hC0.le (μ.apply_nonneg Cᶜ) (by rw [μ.map_compl]; ring)
      (localize μ C hC0)
      (localize μ Cᶜ (by rw [μ.map_compl]; linarith)) = μ := by
  ext D
  simp only [convexComb_apply, localize_apply]
  have hCc_pos : 0 < μ Cᶜ := by rw [μ.map_compl]; linarith
  rw [mul_div_cancel₀ _ hC0.ne', mul_div_cancel₀ _ hCc_pos.ne']
  exact map_inf_add_map_inf_compl μ D C

/-- Pushforward `f(μ)` of a Keisler measure along an `A`-definable map `f : (α → M) → (β → M)`. -/
noncomputable def pushforward [Finite β] (μ : L.KeislerMeasure A α) {f : (α → M) → (β → M)}
    (hf : A.DefinableMap L f) : L.KeislerMeasure A β :=
  comap (DefinableSet.preimageHom hf) μ

/-- Evaluation of `KeislerMeasure.pushforward`. -/
@[simp, grind =]
theorem pushforward_apply [Finite β] (μ : L.KeislerMeasure A α) {f : (α → M) → (β → M)}
    (hf : A.DefinableMap L f) (E : L.DefinableSet A β) :
    pushforward μ hf E = μ (DefinableSet.preimage hf E) := by
  simp [pushforward]

/-- Definability of the diagonal map `a ↦ Sum.elim a a`. -/
theorem definableMap_diag (A : Set M) (α : Type u₁) :
    A.DefinableMap L (fun a : α → M ↦ Sum.elim a a) := by
  intro z
  cases z with
  | inl i => exact Set.DefinableFun.proj (L := L) (A := A) (i := i)
  | inr i => exact Set.DefinableFun.proj (L := L) (A := A) (i := i)

/-- Diagonal measure `Δ_{xy}(μ)` pushed forward along `a ↦ Sum.elim a a : (α → M) → (α ⊕ α → M)`. -/
noncomputable def diag [Finite α] (μ : L.KeislerMeasure A α) : L.KeislerMeasure A (α ⊕ α) :=
  pushforward μ (definableMap_diag A α)

/-- Evaluation of `KeislerMeasure.diag`. -/
@[simp, grind =]
theorem diag_apply [Finite α] (μ : L.KeislerMeasure A α) (S : L.DefinableSet A (α ⊕ α)) :
    diag μ S = μ (DefinableSet.preimage (definableMap_diag A α) S) := by
  simp [diag]

/-- Left marginal of `Δ_{xy}(μ)` is `μ`. -/
@[simp]
theorem projLeft_diag [Finite α] (μ : L.KeislerMeasure A α) : projLeft (diag μ) = μ := by
  ext D
  rw [projLeft_apply, diag_apply]
  congr 1

/-- Right marginal of `Δ_{xy}(μ)` is `μ`. -/
@[simp]
theorem projRight_diag [Finite α] (μ : L.KeislerMeasure A α) : projRight (diag μ) = μ := by
  ext D
  rw [projRight_apply, diag_apply]
  congr 1

/-- Automorphism pushforward `σ_*(ω)` on global Keisler measures, defined by
`σ_*(ω)(D) = ω(σ⁻¹(D))`. -/
noncomputable def autPushforward (σ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) α) :
    L.KeislerMeasure (Set.univ : Set M) α :=
  comap (DefinableSet.mapEquivHom σ.symm) ω

/-- Evaluation of `KeislerMeasure.autPushforward`. -/
@[simp, grind =]
theorem autPushforward_apply (σ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) α)
    (D : L.DefinableSet (Set.univ : Set M) α) :
    autPushforward σ ω D = ω (DefinableSet.mapEquiv σ.symm D) := by
  simp [autPushforward]

/-- `autPushforward` by the identity automorphism is the identity. -/
@[simp]
theorem autPushforward_refl (ω : L.KeislerMeasure (Set.univ : Set M) α) :
    autPushforward (FirstOrder.Language.Equiv.refl L M) ω = ω := by
  ext D
  rw [autPushforward_apply]
  congr 1; ext a; simp; rfl

/-- Functoriality of `autPushforward`: `(σ₁ ∘ σ₂)_*(ω) = (σ₁)_*((σ₂)_*(ω))`. -/
theorem autPushforward_comp (σ₁ σ₂ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) α) :
    autPushforward (σ₁.comp σ₂) ω = autPushforward σ₁ (autPushforward σ₂ ω) := by
  ext D
  rw [autPushforward_apply, autPushforward_apply, autPushforward_apply]
  congr 1; ext a; simp; rfl

/-- `autPushforward σ` and `autPushforward σ.symm` are mutual inverses. -/
@[simp]
theorem autPushforward_symm_self (σ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) α) :
    autPushforward σ.symm (autPushforward σ ω) = ω := by
  rw [← autPushforward_comp, FirstOrder.Language.Equiv.symm_comp_self, autPushforward_refl]

/-- `autPushforward σ.symm` followed by `autPushforward σ` is the identity. -/
@[simp]
theorem autPushforward_self_symm (σ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) α) :
    autPushforward σ (autPushforward σ.symm ω) = ω := by
  rw [← autPushforward_comp, FirstOrder.Language.Equiv.self_comp_symm, autPushforward_refl]

/-- `autPushforward` preserves convex combinations. -/
theorem autPushforward_convexComb (σ : M ≃[L] M) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r + s = 1) (ω₁ ω₂ : L.KeislerMeasure (Set.univ : Set M) α) :
    autPushforward σ (convexComb r s hr hs hrs ω₁ ω₂) =
      convexComb r s hr hs hrs (autPushforward σ ω₁) (autPushforward σ ω₂) := by
  ext D; simp

/-- `autPushforward` commutes with `projLeft`. -/
@[simp]
theorem projLeft_autPushforward (σ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) (α ⊕ β)) :
    projLeft (autPushforward σ ω) = autPushforward σ (projLeft ω) := by
  ext D
  rw [projLeft_apply, autPushforward_apply, autPushforward_apply, projLeft_apply]
  congr 1; ext a; simp; rfl

/-- `autPushforward` commutes with `projRight`. -/
@[simp]
theorem projRight_autPushforward (σ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) (α ⊕ β)) :
    projRight (autPushforward σ ω) = autPushforward σ (projRight ω) := by
  ext E
  rw [projRight_apply, autPushforward_apply, autPushforward_apply, projRight_apply]
  congr 1; ext a; simp; rfl

/-- If `σ` fixes `A` pointwise, then `(σ_* ω)|_A = ω|_A`. -/
theorem restrict_autPushforward_of_fixesPointwise {σ : M ≃[L] M} (hσ : σ.FixesPointwise A)
    (ω : L.KeislerMeasure (Set.univ : Set M) α) :
    restrict (Set.subset_univ A) (autPushforward σ ω) = restrict (Set.subset_univ A) ω := by
  ext D
  rw [restrict_apply, autPushforward_apply, restrict_apply,
    DefinableSet.mapEquiv_mono_of_fixesPointwise hσ.symm]

/-- Evaluation of `σ_* ω` on a parameter fiber `φ.fiber M b` shifts `b` to `σ⁻¹ ∘ b`. -/
theorem autPushforward_apply_fiber (σ : M ≃[L] M) (ω : L.KeislerMeasure (Set.univ : Set M) α)
    (φ : L.Formula (α ⊕ β)) (b : β → M) :
    autPushforward σ ω (DefinableSet.ofFiber φ b) =
      ω (DefinableSet.ofFiber φ (σ.symm ∘ b)) := by
  rw [autPushforward_apply]
  congr 1; ext a
  simp only [DefinableSet.mem_mapEquiv_iff, DefinableSet.mem_ofFiber_iff]
  have hcomp : Sum.elim (σ.symm.symm ∘ a) b = σ ∘ Sum.elim a (σ.symm ∘ b) := by
    ext (i | j) <;> simp
  rw [hcomp, StrongHomClass.realize_formula]

end ChargeBridge

/-! ### 2. Dirac Type Measures and Supports -/

section DiracAndSupport

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {A B : Set M} {α : Type u₁} {β : Type u₂}

/-- The support `supp(μ)` of a Keisler measure `μ : L.KeislerMeasure A α`: the set of complete
types `p ∈ S_α(A)` such that every `A`-definable set containing `p` has strictly positive
`μ`-measure. -/
def support (μ : L.KeislerMeasure A α) : Set ((L[[A]].completeTheory M).CompleteType α) :=
  {p | ∀ D : L.DefinableSet A α, DefinableSet.memCompleteType D p → 0 < μ D}

/-- Definitional equality for `KeislerMeasure.support`. -/
theorem support_def (μ : L.KeislerMeasure A α) :
    support μ = {p | ∀ D : L.DefinableSet A α, DefinableSet.memCompleteType D p → 0 < μ D} := by
  rfl

/-- Membership characterization for `KeislerMeasure.support`. -/
@[grind =]
theorem mem_support_iff (μ : L.KeislerMeasure A α)
    (p : (L[[A]].completeTheory M).CompleteType α) :
    p ∈ support μ ↔ ∀ D : L.DefinableSet A α, DefinableSet.memCompleteType D p → 0 < μ D := by
  rfl

variable [Nonempty M]

/-- The Dirac Keisler measure `δ_p` concentrated on a complete type
`p : (L[[A]].completeTheory M).CompleteType α`. -/
noncomputable def diracType (p : (L[[A]].completeTheory M).CompleteType α) :
    L.KeislerMeasure A α where
  toFun D := by classical exact if DefinableSet.memCompleteType D p then 1 else 0
  map_bot' := by
    classical
    have hnot : ¬ DefinableSet.memCompleteType (⊥ : L.DefinableSet A α) p := by
      change p ∉ DefinableSet.typeSet (⊥ : L.DefinableSet A α)
      rw [DefinableSet.typeSet_bot]; exact Set.notMem_empty p
    simp [hnot]
  map_top' := by
    classical
    have hmem : DefinableSet.memCompleteType (⊤ : L.DefinableSet A α) p := by
      change p ∈ DefinableSet.typeSet (⊤ : L.DefinableSet A α)
      rw [DefinableSet.typeSet_top]; exact Set.mem_univ p
    simp [hmem]
  nonneg' D := by classical split_ifs <;> norm_num
  map_sup_disjoint' D E h := by
    classical
    have hdisj_ts : ¬ (DefinableSet.memCompleteType D p ∧ DefinableSet.memCompleteType E p) := by
      rintro ⟨hD, hE⟩
      have hmem : p ∈ DefinableSet.typeSet (D ⊓ E) := by
        rw [DefinableSet.typeSet_inf]; exact ⟨hD, hE⟩
      rw [disjoint_iff.mp h, DefinableSet.typeSet_bot] at hmem
      exact hmem
    have hsup_ts : DefinableSet.memCompleteType (D ⊔ E) p ↔
        DefinableSet.memCompleteType D p ∨ DefinableSet.memCompleteType E p := by
      change p ∈ DefinableSet.typeSet (D ⊔ E) ↔
        p ∈ DefinableSet.typeSet D ∨ p ∈ DefinableSet.typeSet E
      rw [DefinableSet.typeSet_sup]; rfl
    by_cases hD : DefinableSet.memCompleteType D p
    · have hE : ¬ DefinableSet.memCompleteType E p := fun hE ↦ hdisj_ts ⟨hD, hE⟩
      simp [hsup_ts.mpr (Or.inl hD), hD, hE]
    · by_cases hE : DefinableSet.memCompleteType E p
      · simp [hsup_ts.mpr (Or.inr hE), hD, hE]
      · have hDE : ¬ DefinableSet.memCompleteType (D ⊔ E) p :=
          fun hDE ↦ (hsup_ts.mp hDE).elim hD hE
        simp [hD, hE, hDE]

/-- Evaluation of `KeislerMeasure.diracType`. -/
@[simp]
theorem diracType_apply (p : (L[[A]].completeTheory M).CompleteType α) (D : L.DefinableSet A α) :
    diracType p D = by classical exact if DefinableSet.memCompleteType D p then 1 else 0 := by
  rfl

/-- `diracType p D = 1` when `DefinableSet.memCompleteType D p`. -/
theorem diracType_apply_of_mem {p : (L[[A]].completeTheory M).CompleteType α}
    {D : L.DefinableSet A α} (h : DefinableSet.memCompleteType D p) : diracType p D = 1 := by
  classical rw [diracType_apply]; exact ite_eq_left h

/-- `diracType p D = 0` when `¬ DefinableSet.memCompleteType D p`. -/
theorem diracType_apply_of_notMem {p : (L[[A]].completeTheory M).CompleteType α}
    {D : L.DefinableSet A α} (h : ¬ DefinableSet.memCompleteType D p) : diracType p D = 0 := by
  classical rw [diracType_apply]; exact ite_eq_right h

/-- `diracType p D = 1 ↔ DefinableSet.memCompleteType D p`. -/
theorem diracType_apply_eq_one_iff (p : (L[[A]].completeTheory M).CompleteType α)
    (D : L.DefinableSet A α) : diracType p D = 1 ↔ DefinableSet.memCompleteType D p := by
  classical rw [diracType_apply]; split_ifs with h <;> simp [h]

/-- `diracType p D = 0 ↔ ¬ DefinableSet.memCompleteType D p`. -/
theorem diracType_apply_eq_zero_iff (p : (L[[A]].completeTheory M).CompleteType α)
    (D : L.DefinableSet A α) : diracType p D = 0 ↔ ¬ DefinableSet.memCompleteType D p := by
  classical rw [diracType_apply]; split_ifs with h <;> simp [h]

/-- The map `p ↦ diracType p` is injective on `(L[[A]].completeTheory M).CompleteType α`. -/
theorem diracType_injective :
    Function.Injective (diracType (L := L) (M := M) (A := A) (α := α)) := by
  intro p q h
  refine SetLike.ext fun φ ↦ ?_
  let ψ : L[[A]].Formula α := Formula.equivSentence.symm φ
  have h1 : diracType p (DefinableSet.ofFormula ψ) = diracType q (DefinableSet.ofFormula ψ) :=
    congrArg (fun μ : L.KeislerMeasure A α ↦ μ (DefinableSet.ofFormula ψ)) h
  have hiff : DefinableSet.memCompleteType (DefinableSet.ofFormula (L := L) (A := A) ψ) p ↔
      DefinableSet.memCompleteType (DefinableSet.ofFormula (L := L) (A := A) ψ) q := by
    rw [← diracType_apply_eq_one_iff, ← diracType_apply_eq_one_iff, h1]
  simpa [ψ] using hiff

/-- `diracType (typeOf a)` equals the realized Dirac measure `dirac L A α a`. -/
theorem diracType_typeOf (a : α → M) :
    diracType ((L[[A]].completeTheory M).typeOf a) =
      FirstOrder.Language.KeislerMeasure.dirac L A α a := by
  ext D
  classical
  rw [diracType_apply, FirstOrder.Language.KeislerMeasure.dirac_apply,
    DefinableSet.memCompleteType_typeOf]
  by_cases ha : a ∈ D <;> simp [ha]

/-- The support of `diracType p` is `{p}`. -/
@[simp]
theorem support_diracType (p : (L[[A]].completeTheory M).CompleteType α) :
    support (diracType p) = {p} := by
  ext q
  simp only [mem_support_iff, Set.mem_singleton_iff]
  constructor
  · intro hq
    refine SetLike.ext fun φ ↦ ?_
    let D : L.DefinableSet A α := DefinableSet.ofFormula (Formula.equivSentence.symm φ)
    have hD_iff : ∀ r : (L[[A]].completeTheory M).CompleteType α,
        DefinableSet.memCompleteType D r ↔ φ ∈ r :=
      fun r ↦ by simp [D]
    constructor
    · intro hφq
      have hpos : 0 < diracType p D := hq D ((hD_iff q).mpr hφq)
      by_contra hφp
      have h0 : diracType p D = 0 := diracType_apply_of_notMem (mt (hD_iff p).mp hφp)
      linarith
    · intro hφp
      by_contra hφq
      have hDc : DefinableSet.memCompleteType Dᶜ q := by
        change q ∈ DefinableSet.typeSet Dᶜ
        rw [DefinableSet.typeSet_compl]; exact mt (hD_iff q).mp hφq
      have hpos : 0 < diracType p Dᶜ := hq Dᶜ hDc
      have h1 : diracType p D = 1 := diracType_apply_of_mem ((hD_iff p).mpr hφp)
      rw [(diracType p).map_compl, h1, sub_self] at hpos
      exact lt_irrefl 0 hpos
  · rintro rfl D hD
    rw [diracType_apply_of_mem hD]
    norm_num

/-- `supp(μ)` is closed in `(L[[A]].completeTheory M).CompleteType α`. -/
theorem isClosed_support (μ : L.KeislerMeasure A α) : IsClosed (support μ) := by
  have hcompl : (support μ)ᶜ =
      ⋃ (D : {D : L.DefinableSet A α // μ D = 0}), DefinableSet.typeSet D.1 := by
    ext p
    simp only [Set.mem_compl_iff, mem_support_iff, not_forall, not_lt, Set.mem_iUnion,
      DefinableSet.mem_typeSet_iff, Subtype.exists]
    constructor
    · rintro ⟨D, hDp, hDle⟩
      exact ⟨D, le_antisymm hDle (μ.apply_nonneg D), hDp⟩
    · rintro ⟨D, hD0, hDp⟩
      exact ⟨D, hDp, hD0.le⟩
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_iUnion fun D ↦ DefinableSet.isOpen_typeSet D.1

/-- `supp(μ)` is compact in `(L[[A]].completeTheory M).CompleteType α`. -/
theorem isCompact_support (μ : L.KeislerMeasure A α) : IsCompact (support μ) :=
  (isClosed_support μ).isCompact

/-- `supp(μ)` is nonempty for every Keisler measure `μ`. -/
theorem support_nonempty (μ : L.KeislerMeasure A α) : (support μ).Nonempty := by
  classical
  by_contra hempty
  have hcov : (Set.univ : Set ((L[[A]].completeTheory M).CompleteType α)) ⊆
      ⋃ (D : {D : L.DefinableSet A α // μ D = 0}), DefinableSet.typeSet D.1 := by
    intro p _
    have hp : p ∉ support μ := fun hp ↦ hempty ⟨p, hp⟩
    rw [mem_support_iff] at hp; push Not at hp
    rcases hp with ⟨D, hDp, hDle⟩
    exact Set.mem_iUnion.mpr ⟨⟨D, le_antisymm hDle (μ.apply_nonneg D)⟩, hDp⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun D : {D : L.DefinableSet A α // μ D = 0} ↦ DefinableSet.typeSet D.1)
    (fun D ↦ DefinableSet.isOpen_typeSet D.1) hcov
  have htop : s.sup (fun D : {D : L.DefinableSet A α // μ D = 0} ↦ D.1) = ⊤ := by
    ext a
    simp only [FirstOrder.Language.DefinableSet.mem_top, iff_true]
    have hp := hs (Set.mem_univ ((L[[A]].completeTheory M).typeOf a))
    simp only [Set.mem_iUnion, DefinableSet.mem_typeSet_iff, DefinableSet.memCompleteType_typeOf]
      at hp
    rcases hp with ⟨D, hDs, haD⟩
    exact Finset.le_sup (f := fun D : {D : L.DefinableSet A α // μ D = 0} ↦ D.1) hDs haD
  have hle : (1 : ℝ) ≤ ∑ D ∈ s, μ D.1 := by
    rw [← μ.map_top, ← htop]
    exact map_finset_sup_le μ s (fun D ↦ D.1)
  have hsum0 : ∑ D ∈ s, μ D.1 = 0 := Finset.sum_eq_zero fun D _ ↦ D.2
  linarith

/-- If `supp(μ) ⊆ DefinableSet.typeSet D`, then `μ D = 1`. -/
theorem apply_eq_one_of_support_subset {μ : L.KeislerMeasure A α} {D : L.DefinableSet A α}
    (h : support μ ⊆ DefinableSet.typeSet D) : μ D = 1 := by
  by_contra hne
  have hpos : 0 < μ Dᶜ := by
    have hlt : μ D < 1 := lt_of_le_of_ne (μ.le_one D) hne
    rw [μ.map_compl]; linarith
  obtain ⟨p, hp⟩ := support_nonempty (localize μ Dᶜ hpos)
  have hpμ : p ∈ support μ := fun E hEp ↦ by
    have hloc : 0 < localize μ Dᶜ hpos E := hp E hEp
    rw [localize_apply] at hloc
    have hnum : 0 < μ (E ⊓ Dᶜ) := (div_pos_iff_of_pos_right hpos).mp hloc
    exact hnum.trans_le (μ.mono inf_le_left)
  have hDp : DefinableSet.memCompleteType D p := h hpμ
  have hlocD : 0 < localize μ Dᶜ hpos D := hp D hDp
  rw [localize_apply, inf_compl_eq_bot, μ.map_bot, zero_div] at hlocD
  exact lt_irrefl 0 hlocD

/-- If `Disjoint (supp(μ)) (DefinableSet.typeSet D)`, then `μ D = 0`. -/
theorem apply_eq_zero_of_disjoint_support {μ : L.KeislerMeasure A α} {D : L.DefinableSet A α}
    (h : Disjoint (support μ) (DefinableSet.typeSet D)) : μ D = 0 := by
  have hsub : support μ ⊆ DefinableSet.typeSet Dᶜ := by
    intro p hp
    rw [DefinableSet.typeSet_compl]
    exact Set.disjoint_left.mp h hp
  have h1 := apply_eq_one_of_support_subset hsub
  rw [μ.map_compl] at h1
  linarith

/-- **Disjoint-Support Clopen Separation**: if two Keisler measures `ν₁, ν₂ : L.KeislerMeasure A α`
have disjoint supports, then there exists an `A`-definable set `D : L.DefinableSet A α` with
`supp(ν₁) ⊆ [D]` and `supp(ν₂) ∩ [D] = ∅` (hence `ν₁ D = 1` and `ν₂ D = 0`). -/
theorem exists_separating_definableSet_of_disjoint_support {ν₁ ν₂ : L.KeislerMeasure A α}
    (hdisj : Disjoint (support ν₁) (support ν₂)) :
    ∃ D : L.DefinableSet A α,
      support ν₁ ⊆ DefinableSet.typeSet D ∧ Disjoint (support ν₂) (DefinableSet.typeSet D) := by
  classical
  have hopen : IsOpen (support ν₂)ᶜ := (isClosed_support ν₂).isOpen_compl
  have hcov : ∀ p ∈ support ν₁, ∃ D : L.DefinableSet A α,
      p ∈ DefinableSet.typeSet D ∧ DefinableSet.typeSet D ⊆ (support ν₂)ᶜ := by
    intro p hp
    have hp2 : p ∈ (support ν₂)ᶜ := Set.disjoint_left.mp hdisj hp
    obtain ⟨U, ⟨φ, rfl⟩, hpU, hUsub⟩ :=
      CompleteType.isTopologicalBasis_range_typesWith.exists_subset_of_mem_open hp2 hopen
    refine ⟨DefinableSet.ofFormula (Formula.equivSentence.symm φ), ?_, ?_⟩
    · rwa [← DefinableSet.typesWith_eq_typeSet]
    · rwa [← DefinableSet.typesWith_eq_typeSet]
  choose fam hfam_mem hfam_sub using hcov
  have hsub_union : support ν₁ ⊆
      ⋃ (p : support ν₁), DefinableSet.typeSet (fam p.1 p.2) := fun p hp ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hfam_mem p hp⟩
  obtain ⟨s, hs⟩ := (isCompact_support ν₁).elim_finite_subcover
    (fun p : support ν₁ ↦ DefinableSet.typeSet (fam p.1 p.2))
    (fun p ↦ DefinableSet.isOpen_typeSet (fam p.1 p.2)) hsub_union
  refine ⟨s.sup fun p ↦ fam p.1 p.2, ?_, ?_⟩
  · intro q hq
    have hqu := hs hq
    simp only [Set.mem_iUnion] at hqu
    rcases hqu with ⟨p, hps, hqp⟩
    exact DefinableSet.typeSet_mono
      (Finset.le_sup (f := fun p : support ν₁ ↦ fam p.1 p.2) hps) hqp
  · rw [Set.disjoint_left]
    intro q hq2 hqD
    have htypeSup : ∀ t : Finset (support ν₁),
        DefinableSet.typeSet (t.sup fun p : support ν₁ ↦ fam p.1 p.2) =
          ⋃ p ∈ t, DefinableSet.typeSet (fam p.1 p.2) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert p t _ ih =>
        rw [Finset.sup_insert, DefinableSet.typeSet_sup, ih, Finset.set_biUnion_insert]
    rw [htypeSup s] at hqD
    simp only [Set.mem_iUnion] at hqD
    rcases hqD with ⟨p, -, hqp⟩
    exact hfam_sub p.1 p.2 hqp hq2

end DiracAndSupport

/-! ### 3. Separated Amalgams -/

section SeparatedAmalgams

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {A : Set M} {α : Type u₁} {β : Type u₂}

/-- A Keisler measure `λ : L.KeislerMeasure A (α ⊕ β)` is a **separated amalgam** if it factors on
definable rectangles:
`λ (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) = π_x(λ)(D) * π_y(λ)(E)` for all
`D : L.DefinableSet A α` and `E : L.DefinableSet A β`. -/
def IsSeparatedAmalgam (lam : L.KeislerMeasure A (α ⊕ β)) : Prop :=
  ∀ (D : L.DefinableSet A α) (E : L.DefinableSet A β),
    lam (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) =
      projLeft lam D * projRight lam E

/-- Definitional equality for `KeislerMeasure.IsSeparatedAmalgam`. -/
theorem isSeparatedAmalgam_def (lam : L.KeislerMeasure A (α ⊕ β)) :
    IsSeparatedAmalgam lam = (∀ (D : L.DefinableSet A α) (E : L.DefinableSet A β),
      lam (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) =
        projLeft lam D * projRight lam E) := by rfl

/-- Unfolding equivalence for `KeislerMeasure.IsSeparatedAmalgam`. -/
@[grind =]
theorem isSeparatedAmalgam_iff {lam : L.KeislerMeasure A (α ⊕ β)} :
    IsSeparatedAmalgam lam ↔ ∀ (D : L.DefinableSet A α) (E : L.DefinableSet A β),
      lam (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) =
        projLeft lam D * projRight lam E := by rfl

/-- Characterization of separated amalgams: `λ` is a separated amalgam iff there exist measures
`μ : L.KeislerMeasure A α` and `ν : L.KeislerMeasure A β` with
`λ (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) = μ D * ν E` for all `D, E`. -/
theorem isSeparatedAmalgam_iff_exists_mul (lam : L.KeislerMeasure A (α ⊕ β)) :
    IsSeparatedAmalgam lam ↔
      ∃ (μ : L.KeislerMeasure A α) (ν : L.KeislerMeasure A β),
        ∀ (D : L.DefinableSet A α) (E : L.DefinableSet A β),
          lam (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) = μ D * ν E := by
  refine ⟨fun h ↦ ⟨projLeft lam, projRight lam, h⟩, ?_⟩
  rintro ⟨μ, ν, hmul⟩
  have hμ : μ = projLeft lam := by
    ext D
    have h1 := hmul D ⊤
    have htop : DefinableSet.cylRight α (⊤ : L.DefinableSet A β) = ⊤ := rfl
    rw [htop, inf_top_eq, ν.map_top, mul_one] at h1
    rw [projLeft_apply]
    exact h1.symm
  have hν : ν = projRight lam := by
    ext E
    have h1 := hmul ⊤ E
    have htop : DefinableSet.cylLeft β (⊤ : L.DefinableSet A α) = ⊤ := rfl
    rw [htop, top_inf_eq, μ.map_top, one_mul] at h1
    rw [projRight_apply]
    exact h1.symm
  subst hμ; subst hν; exact hmul

/-- Existence of separated amalgams: for any `μ : L.KeislerMeasure A α` and
`ν : L.KeislerMeasure A β`, there exists a separated amalgam `ω : L.KeislerMeasure A (α ⊕ β)`
with `π_x(ω) = μ` and `π_y(ω) = ν`. -/
theorem exists_separatedAmalgam (μ : L.KeislerMeasure A α) (ν : L.KeislerMeasure A β) :
    ∃ ω : L.KeislerMeasure A (α ⊕ β),
      IsSeparatedAmalgam ω ∧ projLeft ω = μ ∧ projRight ω = ν := by
  obtain ⟨c, hcp, hrect⟩ := BooleanAlgebra.Charge.exists_prod_charge
    (DefinableSet.cylLeftHom A α β) (DefinableSet.cylRightHom A α β)
    (fun D E h ↦ DefinableSet.cylLeft_inf_cylRight_eq_bot_iff.mp (by simpa using h))
    (toCharge μ) (toCharge ν) (toCharge_isProb μ) (toCharge_isProb ν)
  let ω : L.KeislerMeasure A (α ⊕ β) := ofCharge c hcp
  have hω_rect : ∀ (D : L.DefinableSet A α) (E : L.DefinableSet A β),
      ω (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) = μ D * ν E :=
    fun D E ↦ by simpa [ω] using hrect D E
  have hleft : projLeft ω = μ := by
    ext D
    have h1 := hω_rect D ⊤
    have htop : DefinableSet.cylRight α (⊤ : L.DefinableSet A β) = ⊤ := rfl
    rw [htop, inf_top_eq, ν.map_top, mul_one] at h1
    rw [projLeft_apply]
    exact h1
  have hright : projRight ω = ν := by
    ext E
    have h1 := hω_rect ⊤ E
    have htop : DefinableSet.cylLeft β (⊤ : L.DefinableSet A α) = ⊤ := rfl
    rw [htop, top_inf_eq, μ.map_top, one_mul] at h1
    rw [projRight_apply]
    exact h1
  exact ⟨ω, (isSeparatedAmalgam_iff_exists_mul ω).mpr ⟨μ, ν, hω_rect⟩, hleft, hright⟩

/-- Any measure `λ` whose left marginal is a Dirac type measure `δ_p` is automatically a separated
amalgam. -/
theorem isSeparatedAmalgam_of_projLeft_eq_diracType [Nonempty M]
    {lam : L.KeislerMeasure A (α ⊕ β)} {p : (L[[A]].completeTheory M).CompleteType α}
    (hp : projLeft lam = diracType p) : IsSeparatedAmalgam lam := by
  intro D E
  by_cases hD : DefinableSet.memCompleteType D p
  · have h1 : projLeft lam D = 1 := by rw [hp, diracType_apply_of_mem hD]
    rw [h1, one_mul, map_cylLeft_inf_of_projLeft_eq_one lam h1 (DefinableSet.cylRight α E),
      projRight_apply]
  · have h0 : projLeft lam D = 0 := by rw [hp, diracType_apply_of_notMem hD]
    rw [h0, zero_mul]
    rw [projLeft_apply] at h0
    exact le_antisymm ((lam.mono inf_le_left).trans_eq h0) (lam.apply_nonneg _)

/-- Any measure `λ` whose right marginal is a Dirac type measure `δ_q` is automatically a separated
amalgam. -/
theorem isSeparatedAmalgam_of_projRight_eq_diracType [Nonempty M]
    {lam : L.KeislerMeasure A (α ⊕ β)} {q : (L[[A]].completeTheory M).CompleteType β}
    (hq : projRight lam = diracType q) : IsSeparatedAmalgam lam := by
  intro D E
  by_cases hE : DefinableSet.memCompleteType E q
  · have h1 : projRight lam E = 1 := by rw [hq, diracType_apply_of_mem hE]
    rw [h1, mul_one, inf_comm,
      map_cylRight_inf_of_projRight_eq_one lam h1 (DefinableSet.cylLeft β D), projLeft_apply]
  · have h0 : projRight lam E = 0 := by rw [hq, diracType_apply_of_notMem hE]
    rw [h0, mul_zero]
    rw [projRight_apply] at h0
    exact le_antisymm ((lam.mono inf_le_right).trans_eq h0) (lam.apply_nonneg _)

/-- Restriction preserves separated amalgams. -/
theorem IsSeparatedAmalgam.restrict {B : Set M} (hBA : B ⊆ A)
    {lam : L.KeislerMeasure A (α ⊕ β)} (h : IsSeparatedAmalgam lam) :
    IsSeparatedAmalgam (restrict hBA lam) := fun D E ↦ by
  rw [restrict_apply, projLeft_restrict, projRight_restrict, restrict_apply, restrict_apply]
  have heq : DefinableSet.mono hBA (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) =
      DefinableSet.cylLeft β (DefinableSet.mono hBA D) ⊓
        DefinableSet.cylRight α (DefinableSet.mono hBA E) := rfl
  rw [heq]
  exact h (DefinableSet.mono hBA D) (DefinableSet.mono hBA E)

/-- Automorphism pushforward preserves separated amalgams. -/
theorem IsSeparatedAmalgam.autPushforward (σ : M ≃[L] M)
    {ω : L.KeislerMeasure (Set.univ : Set M) (α ⊕ β)} (h : IsSeparatedAmalgam ω) :
    IsSeparatedAmalgam (autPushforward σ ω) := fun D E ↦ by
  rw [autPushforward_apply, projLeft_autPushforward, projRight_autPushforward,
    autPushforward_apply, autPushforward_apply]
  have heq : DefinableSet.mapEquiv σ.symm
      (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) =
      DefinableSet.cylLeft β (DefinableSet.mapEquiv σ.symm D) ⊓
        DefinableSet.cylRight α (DefinableSet.mapEquiv σ.symm E) := by
    ext w; simp; rfl
  rw [heq]
  exact h (DefinableSet.mapEquiv σ.symm D) (DefinableSet.mapEquiv σ.symm E)

end SeparatedAmalgams

/-! ### 4. Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive witness: on `ℤ` in `Language.empty`, the uniform two-point measure on `0` and `1`
admits a separated amalgam on `Unit ⊕ Unit`. -/
theorem exists_nontrivial_separatedAmalgam :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ∃ ω : Language.empty.KeislerMeasure (Set.univ : Set ℤ) (Unit ⊕ Unit),
      IsSeparatedAmalgam ω := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let μ := convexComb (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
      (fun _ ↦ (0 : ℤ)))
    (FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
      (fun _ ↦ (1 : ℤ)))
  obtain ⟨ω, hω, -, -⟩ := exists_separatedAmalgam μ μ
  exact ⟨ω, hω⟩

/-- Negative witness: on `ℤ` in `Language.empty`, the diagonal measure `Δ(½ δ_0 + ½ δ_1)` is not a
separated amalgam (since `Δ({0} × {1}) = 0 ≠ 1/4`). -/
theorem exists_nontrivial_not_separatedAmalgam :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ∃ ω : Language.empty.KeislerMeasure (Set.univ : Set ℤ) (Unit ⊕ Unit),
      ¬ IsSeparatedAmalgam ω := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let μ := convexComb (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
      (fun _ ↦ (0 : ℤ)))
    (FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
      (fun _ ↦ (1 : ℤ)))
  refine ⟨diag μ, fun hsep ↦ ?_⟩
  let D₀ : Language.empty.DefinableSet (Set.univ : Set ℤ) Unit :=
    ⟨{v : Unit → ℤ | v () = 0},
      ⟨(Term.var ()).equal (Language.empty.con (⟨0, Set.mem_univ 0⟩ : (Set.univ : Set ℤ))).term,
        by ext v; simp⟩⟩
  let D₁ : Language.empty.DefinableSet (Set.univ : Set ℤ) Unit :=
    ⟨{v : Unit → ℤ | v () = 1},
      ⟨(Term.var ()).equal (Language.empty.con (⟨1, Set.mem_univ 1⟩ : (Set.univ : Set ℤ))).term,
        by ext v; simp⟩⟩
  have h := hsep D₀ D₁
  rw [projLeft_diag, projRight_diag] at h
  have hL : diag μ (DefinableSet.cylLeft Unit D₀ ⊓ DefinableSet.cylRight Unit D₁) = 0 := by
    have hbot : DefinableSet.preimage
        (definableMap_diag (L := Language.empty) (Set.univ : Set ℤ) Unit)
        (DefinableSet.cylLeft Unit D₀ ⊓ DefinableSet.cylRight Unit D₁) = ⊥ := by
      ext a
      simp only [DefinableSet.mem_preimage_iff, FirstOrder.Language.DefinableSet.mem_inf,
        DefinableSet.mem_cylLeft_iff, DefinableSet.mem_cylRight_iff,
        FirstOrder.Language.DefinableSet.notMem_bot, iff_false]
      rintro ⟨h0, h1⟩
      change a () = 0 at h0
      change a () = 1 at h1
      omega
    rw [diag_apply, hbot, μ.map_bot]
  have hD0 : μ D₀ = 1 / 2 := by
    simp only [μ, convexComb_apply, FirstOrder.Language.KeislerMeasure.dirac_apply, Set.indicator]
    have hm0 : (fun _ : Unit ↦ (0 : ℤ)) ∈ (D₀ : Set (Unit → ℤ)) := rfl
    have hm1 : (fun _ : Unit ↦ (1 : ℤ)) ∉ (D₀ : Set (Unit → ℤ)) := by
      change (1 : ℤ) ≠ 0; omega
    simp [hm0, hm1]
  have hD1 : μ D₁ = 1 / 2 := by
    simp only [μ, convexComb_apply, FirstOrder.Language.KeislerMeasure.dirac_apply, Set.indicator]
    have hm0 : (fun _ : Unit ↦ (0 : ℤ)) ∉ (D₁ : Set (Unit → ℤ)) := by
      change (0 : ℤ) ≠ 1; omega
    have hm1 : (fun _ : Unit ↦ (1 : ℤ)) ∈ (D₁ : Set (Unit → ℤ)) := rfl
    simp [hm0, hm1]
  rw [hL, hD0, hD1] at h
  norm_num at h

end Witnesses

end KeislerMeasure

end PaperLib.FirstOrder.Language
