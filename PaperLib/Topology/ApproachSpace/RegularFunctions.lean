module

public import PaperLib.Topology.ApproachSpace.Defs
public import PaperLib.Topology.LawvereMetric.Defs

/-!
# Regular Functions, Saturation, and Specialization Metric on Approach Spaces

This module develops lower regular functions (`ApproachSpace.IsLowerRegular`), lower regular
function frames (`ApproachSpace.IsLowerRegularFrame`), upper regular functions
(`ApproachSpace.IsUpperRegular`), their bundled complete lattices (`ApproachSpace.LowerRegular`
and `ApproachSpace.UpperRegular`), contractions via regular functions, subspace extension, the
specialization Lawvere metric `ApproachSpace.specMetric`, and saturation
(`ApproachSpace.IsSaturated`, `ApproachSpace.saturation`).

## Main declarations

- `ApproachSpace.IsLowerRegular`, `ApproachSpace.isLowerRegular_iff`,
  `ApproachSpace.isLowerRegular_iff_le_add`, `ApproachSpace.IsLowerRegular.le_add_sSup`:
  lower regular functions as contractions into $\mathbb{P}$.
- `ApproachSpace.IsLowerRegularFrame`, `ApproachSpace.isLowerRegularFrame_lowerRegular`,
  `ApproachSpace.approachSpaceOfFrame`, `ApproachSpace.isLowerRegular_approachSpaceOfFrame_iff`,
  `ApproachSpace.approachSpaceOfFrame_lowerRegular_eq`: frames and approach space correspondence.
- `ApproachSpace.isLowerRegular_appDist_set`, `ApproachSpace.isLowerRegular_appDist_singleton`,
  `ApproachSpace.rhoDist_appDist_singleton`: distance regularity and Yoneda identity.
- `ApproachSpace.LowerRegular`, `ApproachSpace.LowerRegular.instCompleteLattice`: bundled lower
  regular complete lattice (`⊥ = 0`, `⊤ = ⊤`, `⊔ = max`, `⊓ = min`, `sSup = sSup`,
  `sInf S = sSup { ψ | ∀ φ ∈ S, ψ ≤ φ }`).
- `ApproachSpace.IsUpperRegular`, `ApproachSpace.isUpperRegular_iff_iSup_lt_top`,
  `ApproachSpace.IsUpperRegular.bddAbove_of_ne_top`, `ApproachSpace.isUpperRegular_iInf`,
  `ApproachSpace.IsUpperRegular.max`, `ApproachSpace.IsUpperRegular.add_const`,
  `ApproachSpace.IsUpperRegular.sub_const`, `ApproachSpace.IsLowerRegular.const_sub_isUpperRegular`,
  `ApproachSpace.lowerRegular_eq_generate`: upper regular functions, `(U1)–(U4)`, and generation.
- `ApproachSpace.UpperRegular`, `ApproachSpace.UpperRegular.instCompleteLattice`: bundled upper
  regular complete lattice (`⊤ = ⊤`, `⊥ = 0`, `⊓ = min`, `⊔ = max`, `sInf = sInf`,
  `sSup S = sInf { ν | ∀ μ ∈ S, μ ≤ ν }`).
- `ApproachSpace.isContraction_iff_forall_isLowerRegular`,
  `ApproachSpace.isContraction_iff_forall_isUpperRegular`,
  `ApproachSpace.isLowerRegular_subspace_iff`: contractions and subspace extension.
- `ApproachSpace.specMetric`, `ApproachSpace.isLawvereMetric_specMetric`,
  `ApproachSpace.IsLowerRegular.isWeight_specMetric`,
  `ApproachSpace.IsUpperRegular.isCoweight_specMetric`, `ApproachSpace.IsSaturated`,
  `ApproachSpace.saturation`, `ApproachSpace.isSaturated_saturation`,
  `ApproachSpace.isSaturated_iff_saturation_eq`, `ApproachSpace.rhoDist_saturation_eq`,
  `ApproachSpace.saturation_eq_iSup_sub_rhoDist`: specialization metric and saturation.
-/

@[expose] public section

open Set Topology
open scoped ENNReal NNReal

namespace Topology.ApproachSpace

section LowerRegularFunctions

variable {X : Type*}

/-- A function $\varphi : X \to [0, \infty]$ on $(X, \delta)$ is *lower regular* if it is a
contraction $(X, \delta) \to \mathbb{P}$ into Lowen's Sierpiński space. -/
def IsLowerRegular {X : Type*} (δ : ApproachSpace X) (φ : X → ℝ≥0∞) : Prop :=
  IsContraction[δ, sierpinski] φ

lemma isLowerRegular_def (δ : ApproachSpace X) (φ : X → ℝ≥0∞) :
    IsLowerRegular δ φ = IsContraction[δ, sierpinski] φ := rfl

@[simp, grind =] lemma isLowerRegular_iff {δ : ApproachSpace X} {φ : X → ℝ≥0∞} :
    IsLowerRegular δ φ ↔ IsContraction[δ, sierpinski] φ := Iff.rfl

/-- Point-to-set supremum characterization of lower regularity on nonempty sets. -/
lemma isLowerRegular_iff_le_add {δ : ApproachSpace X} {φ : X → ℝ≥0∞} :
    IsLowerRegular δ φ ↔
      ∀ (x : X) (A : Set X), A.Nonempty → φ x ≤ δ.appDist x A + sSup (φ '' A) :=
  isContraction_sierpinski_iff

lemma IsLowerRegular.le_add_sSup {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) (x : X) {A : Set X} (hA : A.Nonempty) :
    φ x ≤ δ.appDist x A + sSup (φ '' A) := isLowerRegular_iff_le_add.mp hφ x A hA

/-- Every constant function $X \to [0, \infty]$ is lower regular. -/
theorem isLowerRegular_const (δ : ApproachSpace X) (c : ℝ≥0∞) :
    IsLowerRegular δ (fun _ : X ↦ c) := isContraction_const c

/-- The constant zero function is lower regular. -/
theorem isLowerRegular_zero (δ : ApproachSpace X) :
    IsLowerRegular δ (fun _ : X ↦ (0 : ℝ≥0∞)) := isLowerRegular_const δ 0

/-- The constant $\infty$ function is lower regular. -/
theorem isLowerRegular_top (δ : ApproachSpace X) :
    IsLowerRegular δ (fun _ : X ↦ (⊤ : ℝ≥0∞)) := isLowerRegular_const δ ⊤

/-- Lower regular functions are closed under adding a constant on the right. -/
theorem IsLowerRegular.add_const {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) (r : ℝ≥0∞) : IsLowerRegular δ (fun x ↦ φ x + r) :=
  (isContraction_sierpinski_add r).comp hφ

/-- Lower regular functions are closed under adding a constant on the left. -/
theorem IsLowerRegular.const_add {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) (r : ℝ≥0∞) : IsLowerRegular δ (fun x ↦ r + φ x) := by
  simpa only [add_comm r] using hφ.add_const r

/-- Lower regular functions are closed under subtracting a constant on the right. -/
theorem IsLowerRegular.sub_const {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) (r : ℝ≥0∞) : IsLowerRegular δ (fun x ↦ φ x - r) :=
  (isContraction_sierpinski_sub r).comp hφ

/-- Pointwise `sSup` of a set of lower regular functions is lower regular. -/
theorem isLowerRegular_sSup {δ : ApproachSpace X} {S : Set (X → ℝ≥0∞)}
    (hS : ∀ φ ∈ S, IsLowerRegular δ φ) : IsLowerRegular δ (sSup S) := by
  rw [isLowerRegular_iff_le_add]
  intro x A hA
  have hle : sSup S ≤ fun y ↦ δ.appDist y A + sSup ((sSup S) '' A) := by
    refine sSup_le fun φ hφ y ↦ (hS φ hφ |>.le_add_sSup y hA).trans (add_le_add le_rfl (sSup_le ?_))
    rintro _ ⟨a, ha, rfl⟩
    exact ((le_sSup hφ : φ ≤ sSup S) a).trans (le_sSup (Set.mem_image_of_mem (sSup S) ha))
  exact hle x

/-- Pointwise `⨆` of lower regular functions is lower regular. -/
theorem isLowerRegular_iSup {ι : Sort*} {δ : ApproachSpace X} {Φ : ι → X → ℝ≥0∞}
    (hΦ : ∀ i : ι, IsLowerRegular δ (Φ i)) : IsLowerRegular δ (⨆ i : ι, Φ i) := by
  rw [← sSup_range]; exact isLowerRegular_sSup (by rintro _ ⟨i, rfl⟩; exact hΦ i)

/-- Explicit-function pointwise `⨆` of lower regular functions is lower regular. -/
theorem isLowerRegular_iSup_apply {ι : Sort*} {δ : ApproachSpace X} {Φ : ι → X → ℝ≥0∞}
    (hΦ : ∀ i : ι, IsLowerRegular δ (Φ i)) : IsLowerRegular δ (fun x ↦ ⨆ i : ι, Φ i x) := by
  simpa only [← iSup_apply] using isLowerRegular_iSup hΦ

private lemma le_appDist_add_min_sSup {δ : ApproachSpace X} {f g : X → ℝ≥0∞}
    (hf : IsLowerRegular δ f) {x : X} {A B : Set X} (hB : B.Nonempty) (hBA : B ⊆ A)
    (hle : ∀ a ∈ B, f a ≤ g a) :
    Min.min (f x) (g x) ≤ δ.appDist x B + sSup ((fun a ↦ Min.min (f a) (g a)) '' A) := by
  refine (min_le_left _ _).trans ((hf.le_add_sSup x hB).trans (add_le_add le_rfl (sSup_le ?_)))
  rintro _ ⟨a, haB, rfl⟩
  simpa only [min_eq_left (hle a haB)] using
    le_sSup (Set.mem_image_of_mem (fun b ↦ Min.min (f b) (g b)) (hBA haB))

/-- Pointwise binary minimum of two lower regular functions is lower regular. -/
theorem IsLowerRegular.min {δ : ApproachSpace X} {φ ψ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) (hψ : IsLowerRegular δ ψ) :
    IsLowerRegular δ (fun x ↦ Min.min (φ x) (ψ x)) := by
  classical
  rw [isLowerRegular_iff_le_add]; intro x A hA
  let A₁ : Set X := { a ∈ A | φ a ≤ ψ a }
  let A₂ : Set X := { a ∈ A | ψ a ≤ φ a }
  have hA_union : A = A₁ ∪ A₂ := by
    ext a; simp only [A₁, A₂, Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun ha ↦ (le_total (φ a) (ψ a)).imp (fun h ↦ ⟨ha, h⟩) (fun h ↦ ⟨ha, h⟩),
      by rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha⟩
  rw [show δ.appDist x A = Min.min (δ.appDist x A₁) (δ.appDist x A₂) by
    rw [← δ.appDist_union x A₁ A₂, ← hA_union]]
  have hb₁ : ∀ (h1 : A₁.Nonempty), Min.min (φ x) (ψ x) ≤
      δ.appDist x A₁ + sSup ((fun a ↦ Min.min (φ a) (ψ a)) '' A) :=
    fun h1 ↦ le_appDist_add_min_sSup hφ h1 (fun _ h ↦ h.1) (fun _ h ↦ h.2)
  have hb₂ : ∀ (h2 : A₂.Nonempty), Min.min (φ x) (ψ x) ≤
      δ.appDist x A₂ + sSup ((fun a ↦ Min.min (φ a) (ψ a)) '' A) := fun h2 ↦ by
    rw [min_comm (φ x)]
    have hswap : (fun a ↦ Min.min (ψ a) (φ a)) = fun a ↦ Min.min (φ a) (ψ a) :=
      funext fun a ↦ min_comm (ψ a) (φ a)
    exact (le_appDist_add_min_sSup hψ h2 (fun _ h ↦ h.1) (fun _ h ↦ h.2)).trans_eq (by rw [hswap])
  rcases A₁.eq_empty_or_nonempty with h1 | h1 <;> rcases A₂.eq_empty_or_nonempty with h2 | h2
  · rw [h1, h2, Set.empty_union] at hA_union; exact (hA.ne_empty hA_union).elim
  · rw [h1, δ.appDist_empty, min_top_left]; exact hb₂ h2
  · rw [h2, δ.appDist_empty, min_top_right]; exact hb₁ h1
  · rcases le_total (δ.appDist x A₁) (δ.appDist x A₂) with hle | hle
    · rw [min_eq_left hle]; exact hb₁ h1
    · rw [min_eq_right hle]; exact hb₂ h2

/-- Pointwise binary maximum of two lower regular functions is lower regular. -/
theorem IsLowerRegular.max {δ : ApproachSpace X} {φ ψ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) (hψ : IsLowerRegular δ ψ) :
    IsLowerRegular δ (fun x ↦ Max.max (φ x) (ψ x)) := by
  have h : (fun x ↦ Max.max (φ x) (ψ x)) = fun x ↦ ⨆ b : Bool, bif b then φ x else ψ x := by
    funext x; rw [iSup_bool_eq]; rfl
  rw [h]; refine isLowerRegular_iSup_apply fun b ↦ ?_; cases b <;> assumption

/-- Pointwise finite infimum over a `Finite` index type of lower regular functions is lower
regular. -/
theorem isLowerRegular_iInf_finite {ι : Type*} [Finite ι] {δ : ApproachSpace X}
    {Φ : ι → X → ℝ≥0∞} (hΦ : ∀ i : ι, IsLowerRegular δ (Φ i)) :
    IsLowerRegular δ (fun x ↦ ⨅ i : ι, Φ i x) := by
  classical
  cases nonempty_fintype ι
  have hfin : ∀ s : Finset ι, IsLowerRegular δ (fun x ↦ s.inf fun i ↦ Φ i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.inf_empty] using isLowerRegular_top δ
    | @insert a s _ ih => simp only [Finset.inf_insert]; exact (hΦ a).min ih
  simpa only [Finset.inf_univ_eq_iInf] using hfin Finset.univ

/-- For any subset $A \subseteq X$, $x \mapsto \delta(x, A)$ is lower regular. -/
theorem isLowerRegular_appDist_set (δ : ApproachSpace X) (A : Set X) :
    IsLowerRegular δ (fun x ↦ δ.appDist x A) := by
  rw [isLowerRegular_iff_le_add]; intro x B _
  refine (δ.appDist_triangle x A B).trans ?_; rw [add_comm, ← sSup_image]

/-- For any point $x \in X$, $y \mapsto \delta(y, \{x\})$ is lower regular. -/
theorem isLowerRegular_appDist_singleton (δ : ApproachSpace X) (x : X) :
    IsLowerRegular δ (fun y ↦ δ.appDist y {x}) := isLowerRegular_appDist_set δ {x}

/-- Yoneda identity for lower regular functions:
$\rho_X(\delta(-, \{x\}), \varphi) = \varphi(x)$. -/
theorem rhoDist_appDist_singleton {δ : ApproachSpace X} (x : X) {φ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) :
    LawvereMetric.rhoDist X (fun y ↦ δ.appDist y {x}) φ = φ x := by
  refine le_antisymm ?_ ?_
  · rw [LawvereMetric.rhoDist_le_iff_le_add]; intro y
    simpa only [Set.image_singleton, sSup_singleton, add_comm] using
      hφ.le_add_sSup y (Set.singleton_nonempty x)
  · simpa only [δ.appDist_singleton x, tsub_zero] using
      LawvereMetric.sub_le_rhoDist (fun y ↦ δ.appDist y {x}) φ x

end LowerRegularFunctions

section LowerRegularFrames

variable {X : Type*}

/-- A *lower regular function frame* on $X$ is a family $L \subseteq [0, \infty]^X$ closed under
arbitrary pointwise suprema, binary pointwise minima, and constant additions and subtractions. -/
structure IsLowerRegularFrame {X : Type*} (L : Set (X → ℝ≥0∞)) : Prop where
  /-- Closed under arbitrary pointwise suprema. -/
  sSup_mem : ∀ S ⊆ L, sSup S ∈ L
  /-- Closed under binary pointwise minima. -/
  min_mem : ∀ φ ∈ L, ∀ ψ ∈ L, (fun x ↦ min (φ x) (ψ x)) ∈ L
  /-- Closed under adding constants in $[0, \infty]$. -/
  add_const_mem : ∀ φ ∈ L, ∀ r : ℝ≥0∞, (fun x ↦ φ x + r) ∈ L
  /-- Closed under subtracting constants in $[0, \infty]$. -/
  sub_const_mem : ∀ φ ∈ L, ∀ r : ℝ≥0∞, (fun x ↦ φ x - r) ∈ L

@[simp, grind =] lemma isLowerRegularFrame_iff {L : Set (X → ℝ≥0∞)} :
    IsLowerRegularFrame L ↔ (∀ S ⊆ L, sSup S ∈ L) ∧
      (∀ φ ∈ L, ∀ ψ ∈ L, (fun x ↦ min (φ x) (ψ x)) ∈ L) ∧
      (∀ φ ∈ L, ∀ r : ℝ≥0∞, (fun x ↦ φ x + r) ∈ L) ∧
      (∀ φ ∈ L, ∀ r : ℝ≥0∞, (fun x ↦ φ x - r) ∈ L) :=
  ⟨fun h ↦ ⟨h.sSup_mem, h.min_mem, h.add_const_mem, h.sub_const_mem⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsLowerRegularFrame

/-- Every lower regular function frame contains the constant zero function (as `sSup ∅`). -/
theorem zero_mem {L : Set (X → ℝ≥0∞)} (hL : IsLowerRegularFrame L) :
    (fun _ : X ↦ (0 : ℝ≥0∞)) ∈ L := by
  have h : (fun _ : X ↦ (0 : ℝ≥0∞)) = sSup ∅ := by funext x; simp
  rw [h]; exact hL.sSup_mem ∅ (Set.empty_subset L)

/-- Every lower regular function frame contains the constant $\infty$ function (via `+ ⊤`). -/
theorem top_mem {L : Set (X → ℝ≥0∞)} (hL : IsLowerRegularFrame L) :
    (fun _ : X ↦ (⊤ : ℝ≥0∞)) ∈ L := by
  simpa only [zero_add] using hL.add_const_mem _ hL.zero_mem ⊤

/-- Every lower regular function frame contains every constant function. -/
theorem const_mem {L : Set (X → ℝ≥0∞)} (hL : IsLowerRegularFrame L) (c : ℝ≥0∞) :
    (fun _ : X ↦ c) ∈ L := by simpa only [zero_add] using hL.add_const_mem _ hL.zero_mem c

/-- Every lower regular function frame is closed under left addition of constants. -/
theorem const_add_mem {L : Set (X → ℝ≥0∞)} (hL : IsLowerRegularFrame L) {φ : X → ℝ≥0∞}
    (hφ : φ ∈ L) (r : ℝ≥0∞) : (fun x ↦ r + φ x) ∈ L := by
  simpa only [add_comm r] using hL.add_const_mem φ hφ r

/-- Every lower regular function frame is closed under arbitrary pointwise `⨆`. -/
theorem iSup_mem {ι : Sort*} {L : Set (X → ℝ≥0∞)} (hL : IsLowerRegularFrame L)
    {Φ : ι → X → ℝ≥0∞} (hΦ : ∀ i : ι, Φ i ∈ L) : (⨆ i : ι, Φ i) ∈ L := by
  rw [← sSup_range]; exact hL.sSup_mem (Set.range Φ) (by rintro _ ⟨i, rfl⟩; exact hΦ i)

/-- Every lower regular function frame is closed under explicit pointwise `⨆`. -/
theorem iSup_apply_mem {ι : Sort*} {L : Set (X → ℝ≥0∞)} (hL : IsLowerRegularFrame L)
    {Φ : ι → X → ℝ≥0∞} (hΦ : ∀ i : ι, Φ i ∈ L) : (fun x ↦ ⨆ i : ι, Φ i x) ∈ L := by
  simpa only [← iSup_apply] using hL.iSup_mem hΦ

/-- Every lower regular function frame is closed under finite pointwise `⨅`. -/
theorem iInf_finite_mem {ι : Type*} [Finite ι] {L : Set (X → ℝ≥0∞)}
    (hL : IsLowerRegularFrame L) {Φ : ι → X → ℝ≥0∞} (hΦ : ∀ i : ι, Φ i ∈ L) :
    (fun x ↦ ⨅ i : ι, Φ i x) ∈ L := by
  classical
  cases nonempty_fintype ι
  have hfin : ∀ s : Finset ι, (fun x ↦ s.inf fun i ↦ Φ i x) ∈ L := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.inf_empty] using hL.top_mem
    | @insert a s _ ih => simp only [Finset.inf_insert]; exact hL.min_mem _ (hΦ a) _ ih
  simpa only [Finset.inf_univ_eq_iInf] using hfin Finset.univ

end IsLowerRegularFrame

/-- The collection of all lower regular functions of $(X, \delta)$ forms a lower regular function
frame. -/
theorem isLowerRegularFrame_lowerRegular (δ : ApproachSpace X) :
    IsLowerRegularFrame { φ : X → ℝ≥0∞ | IsLowerRegular δ φ } where
  sSup_mem _ hS := isLowerRegular_sSup hS
  min_mem _ hφ _ hψ := hφ.min hψ
  add_const_mem _ hφ r := hφ.add_const r
  sub_const_mem _ hφ r := hφ.sub_const r

/-- The approach space induced by a lower regular function frame $L \subseteq [0, \infty]^X$. -/
@[instance_reducible]
noncomputable def approachSpaceOfFrame (L : Set (X → ℝ≥0∞)) (hL : IsLowerRegularFrame L) :
    ApproachSpace X where
  appDist x A := ⨆ φ : { φ : X → ℝ≥0∞ // φ ∈ L ∧ ∀ a ∈ A, φ a = 0 }, φ.1 x
  appDist_singleton x := le_antisymm (iSup_le fun φ ↦ (φ.2.2 x (Set.mem_singleton x)).le) zero_le
  appDist_empty x := le_antisymm le_top <| le_iSup_of_le
    ⟨fun _ ↦ ⊤, hL.top_mem, fun a ha ↦ (Set.notMem_empty a ha).elim⟩ le_rfl
  appDist_union x A B := by
    refine le_antisymm (le_min (iSup_le fun φ ↦ ?_) (iSup_le fun φ ↦ ?_)) ?_
    · exact le_iSup_of_le ⟨φ.1, φ.2.1, fun a ha ↦ φ.2.2 a (Set.mem_union_left B ha)⟩ le_rfl
    · exact le_iSup_of_le ⟨φ.1, φ.2.1, fun b hb ↦ φ.2.2 b (Set.mem_union_right A hb)⟩ le_rfl
    · refine le_of_forall_lt fun c hc ↦ ?_
      rw [lt_min_iff, lt_iSup_iff, lt_iSup_iff] at hc; obtain ⟨⟨φ, hφc⟩, ⟨ψ, hψc⟩⟩ := hc
      exact (lt_min hφc hψc).trans_le <| le_iSup_of_le
        ⟨fun y ↦ min (φ.1 y) (ψ.1 y), hL.min_mem φ.1 φ.2.1 ψ.1 ψ.2.1, by
          rintro a (ha | ha)
          · simp only [φ.2.2 a ha, zero_le, min_eq_left]
          · simp only [ψ.2.2 a ha, zero_le, min_eq_right]⟩ le_rfl
  appDist_triangle x A B := by
    refine iSup_le fun φ ↦ ?_
    let s : ℝ≥0∞ := ⨆ b ∈ B, ⨆ χ : { χ : X → ℝ≥0∞ // χ ∈ L ∧ ∀ a ∈ A, χ a = 0 }, χ.1 b
    have hψ_zero : ∀ b ∈ B, φ.1 b - s = 0 := fun b hb ↦ tsub_eq_zero_of_le <|
      (le_iSup_of_le φ le_rfl).trans (le_iSup₂ (f := fun b _ ↦
        ⨆ χ : { χ : X → ℝ≥0∞ // χ ∈ L ∧ ∀ a ∈ A, χ a = 0 }, χ.1 b) b hb)
    exact tsub_le_iff_left.mp (le_iSup_of_le
      ⟨fun y ↦ φ.1 y - s, hL.sub_const_mem φ.1 φ.2.1 s, hψ_zero⟩ le_rfl)

lemma approachSpaceOfFrame_appDist (L : Set (X → ℝ≥0∞)) (hL : IsLowerRegularFrame L)
    (x : X) (A : Set X) :
    (approachSpaceOfFrame L hL).appDist x A =
      ⨆ φ : { φ : X → ℝ≥0∞ // φ ∈ L ∧ ∀ a ∈ A, φ a = 0 }, φ.1 x := rfl

private lemma exists_mem_frame_approx {X Y : Type*} {L : Set (X → ℝ≥0∞)}
    (hL : IsLowerRegularFrame L) (f : Y → X) (φ : Y → ℝ≥0∞) (d : Set Y → X → ℝ≥0∞)
    (hdL : ∀ S : Set Y, d S ∈ L) (hdEmpty : ∀ x : X, d ∅ x = ⊤)
    (hd0 : ∀ (S : Set Y) (y : Y), y ∈ S → d S (f y) = 0)
    (hφ : ∀ (y : Y) (S : Set Y), S.Nonempty → φ y ≤ d S (f y) + sSup (φ '' S))
    (y₀ : Y) {M : ℝ≥0∞} (hM : M < φ y₀) :
    ∃ ψ ∈ L, (∀ y : Y, ψ (f y) ≤ φ y) ∧ M ≤ ψ (f y₀) := by
  classical
  obtain ⟨M', hMM', hM'φ⟩ := exists_between hM
  lift M to ℝ≥0 using (hMM'.trans hM'φ).ne_top; lift M' to ℝ≥0 using hM'φ.ne_top
  have hlt : M < M' := ENNReal.coe_lt_coe.mp hMM'
  let ε : ℝ≥0 := M' - M
  obtain ⟨N, hN⟩ := exists_nat_gt (M' / ε)
  have hM'N : (M' : ℝ≥0∞) ≤ (N : ℝ≥0∞) * (ε : ℝ≥0∞) := by
    have h1 : M' ≤ (N : ℝ≥0) * ε := ((div_lt_iff₀ (tsub_pos_of_lt hlt)).mp hN).le; exact_mod_cast h1
  let B : Fin (N + 1) → Set Y := fun k ↦ { y : Y | φ y ≤ (k.1 : ℝ≥0∞) * (ε : ℝ≥0∞) }
  let ψ : X → ℝ≥0∞ := fun x ↦ min ((N : ℝ≥0∞) * (ε : ℝ≥0∞))
    (⨅ k : Fin (N + 1), (k.1 : ℝ≥0∞) * (ε : ℝ≥0∞) + d (B k) x) - (ε : ℝ≥0∞)
  refine ⟨ψ, hL.sub_const_mem _ (hL.min_mem _ (hL.const_mem _) _
    (hL.iInf_finite_mem fun k ↦ hL.const_add_mem (hdL (B k)) _)) _, fun y ↦ ?_, ?_⟩
  · rcases le_total ((N : ℝ≥0∞) * (ε : ℝ≥0∞)) (φ y) with hle | hlt_y
    · exact (tsub_le_self.trans (min_le_left _ _)).trans hle
    · have hex : ∃ k : ℕ, φ y ≤ (k : ℝ≥0∞) * (ε : ℝ≥0∞) := ⟨N, hlt_y⟩
      generalize hk_def : Nat.find hex = k
      have hk_spec : φ y ≤ (k : ℝ≥0∞) * (ε : ℝ≥0∞) := hk_def ▸ Nat.find_spec hex
      let kf : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le (hk_def ▸ Nat.find_min' hex hlt_y)⟩
      have hiInf_le : (⨅ j : Fin (N + 1), (j.1 : ℝ≥0∞) * (ε : ℝ≥0∞) + d (B j) (f y)) ≤
          (k : ℝ≥0∞) * (ε : ℝ≥0∞) :=
        (iInf_le (fun j : Fin (N + 1) ↦ (j.1 : ℝ≥0∞) * (ε : ℝ≥0∞) + d (B j) (f y)) kf).trans_eq
          (by rw [hd0 (B kf) y hk_spec, add_zero])
      have hψ_le : ψ (f y) ≤ (k : ℝ≥0∞) * (ε : ℝ≥0∞) - (ε : ℝ≥0∞) :=
        tsub_le_tsub_right ((min_le_right _ _).trans hiInf_le) _
      cases k with
      | zero => rw [Nat.cast_zero, zero_mul, zero_tsub] at hψ_le; exact hψ_le.trans zero_le
      | succ m =>
        have hlt_m : (m : ℝ≥0∞) * (ε : ℝ≥0∞) < φ y :=
          lt_of_not_ge (Nat.find_min hex (hk_def ▸ Nat.lt_succ_self m))
        have hsub : ((m + 1 : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) - (ε : ℝ≥0∞) =
            (m : ℝ≥0∞) * (ε : ℝ≥0∞) := by
          rw [Nat.cast_succ, add_mul, one_mul, ENNReal.add_sub_cancel_right ENNReal.coe_ne_top]
        rw [hsub] at hψ_le; exact hψ_le.trans (le_of_lt hlt_m)
  · have hM'le : (M' : ℝ≥0∞) ≤ min ((N : ℝ≥0∞) * (ε : ℝ≥0∞))
        (⨅ k : Fin (N + 1), (k.1 : ℝ≥0∞) * (ε : ℝ≥0∞) + d (B k) (f y₀)) := by
      refine le_min hM'N (le_iInf fun k ↦ ?_)
      rcases (B k).eq_empty_or_nonempty with hBk | hBk
      · rw [hBk, hdEmpty (f y₀), add_top]; exact le_top
      · refine (le_of_lt hM'φ).trans ((hφ y₀ (B k) hBk).trans ?_)
        rw [add_comm]; exact add_le_add (sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hy)) le_rfl
    have hMsub : (M : ℝ≥0∞) = (M' : ℝ≥0∞) - (ε : ℝ≥0∞) := by
      rw [← add_tsub_cancel_of_le hlt.le, ENNReal.coe_add,
        ENNReal.add_sub_cancel_right ENNReal.coe_ne_top]
    exact hMsub.symm ▸ tsub_le_tsub_right hM'le (ε : ℝ≥0∞)

private lemma iSup_mem_frame_eq {X Y : Type*} {L : Set (X → ℝ≥0∞)}
    (hL : IsLowerRegularFrame L) (f : Y → X) (φ : Y → ℝ≥0∞) (d : Set Y → X → ℝ≥0∞)
    (hdL : ∀ S : Set Y, d S ∈ L) (hdEmpty : ∀ x : X, d ∅ x = ⊤)
    (hd0 : ∀ (S : Set Y) (y : Y), y ∈ S → d S (f y) = 0)
    (hφ : ∀ (y : Y) (S : Set Y), S.Nonempty → φ y ≤ d S (f y) + sSup (φ '' S)) :
    ∃ ψ ∈ L, ∀ y : Y, ψ (f y) = φ y := by
  let Ψ : X → ℝ≥0∞ := ⨆ g : { ψ : X → ℝ≥0∞ // ψ ∈ L ∧ ∀ y : Y, ψ (f y) ≤ φ y }, g.1
  refine ⟨Ψ, hL.iSup_mem fun g ↦ g.2.1, fun y₀ ↦ le_antisymm ?_ ?_⟩
  · dsimp only [Ψ]; rw [iSup_apply]; exact iSup_le fun g ↦ g.2.2 y₀
  · refine le_of_forall_lt fun M hM ↦ ?_
    obtain ⟨M', hMM', hM'φ⟩ := exists_between hM
    obtain ⟨ψ, hψL, hψ_le, hMψ⟩ :=
      exists_mem_frame_approx hL f φ d hdL hdEmpty hd0 hφ y₀ hM'φ
    refine hMM'.trans_le (hMψ.trans ?_); dsimp only [Ψ]; rw [iSup_apply]
    exact le_iSup
      (fun g : { ψ : X → ℝ≥0∞ // ψ ∈ L ∧ ∀ y : Y, ψ (f y) ≤ φ y } ↦ g.1 (f y₀)) ⟨ψ, hψL, hψ_le⟩

/-- A function $\varphi : X \to [0, \infty]$ is lower regular for `approachSpaceOfFrame L hL`
iff $\varphi \in L$. -/
theorem isLowerRegular_approachSpaceOfFrame_iff (L : Set (X → ℝ≥0∞)) (hL : IsLowerRegularFrame L)
    (φ : X → ℝ≥0∞) : IsLowerRegular (approachSpaceOfFrame L hL) φ ↔ φ ∈ L := by
  constructor
  · intro hφ
    have hdL : ∀ S : Set X, (fun x ↦ (approachSpaceOfFrame L hL).appDist x S) ∈ L := fun S ↦ by
      simpa only [approachSpaceOfFrame_appDist] using hL.iSup_apply_mem fun χ ↦ χ.2.1
    obtain ⟨ψ, hψL, hψ_eq⟩ := iSup_mem_frame_eq hL id φ
      (fun S x ↦ (approachSpaceOfFrame L hL).appDist x S) hdL
      (fun x ↦ (approachSpaceOfFrame L hL).appDist_empty x)
      (fun S y hy ↦ (approachSpaceOfFrame L hL).appDist_eq_zero_of_mem hy)
      (fun y S hS ↦ hφ.le_add_sSup y hS)
    exact (funext hψ_eq : ψ = φ) ▸ hψL
  · intro hφ; rw [isLowerRegular_iff_le_add]; intro x A _
    let s : ℝ≥0∞ := sSup (φ '' A)
    have hψ0 : ∀ a ∈ A, φ a - s = 0 := fun a ha ↦
      tsub_eq_zero_of_le (le_sSup (Set.mem_image_of_mem φ ha))
    have hle : φ x - s ≤ (approachSpaceOfFrame L hL).appDist x A := by
      rw [approachSpaceOfFrame_appDist]
      exact le_iSup_of_le ⟨fun y ↦ φ y - s, hL.sub_const_mem φ hφ s, hψ0⟩ le_rfl
    rw [add_comm]; exact tsub_le_iff_left.mp hle

/-- Reconstructing an approach space from its lower regular functions recovers the original
approach space structure. -/
theorem approachSpaceOfFrame_lowerRegular_eq (δ : ApproachSpace X) :
    approachSpaceOfFrame { φ : X → ℝ≥0∞ | IsLowerRegular δ φ }
      (isLowerRegularFrame_lowerRegular δ) = δ := by
  ext x A; rw [approachSpaceOfFrame_appDist]
  refine le_antisymm (iSup_le fun φ ↦ ?_) ?_
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [δ.appDist_empty]; exact le_top
    · have hs : sSup (φ.1 '' A) = 0 := by
        rw [← nonpos_iff_eq_zero]; exact sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact (φ.2.2 a ha).le)
      simpa only [hs, add_zero] using φ.2.1.le_add_sSup x hA
  · exact le_iSup_of_le ⟨fun y ↦ δ.appDist y A, isLowerRegular_appDist_set δ A,
      fun a ha ↦ δ.appDist_eq_zero_of_mem ha⟩ le_rfl

end LowerRegularFrames

section BundledLowerRegular

/-- Bundled lower regular functions $X \to [0, \infty]$ on an approach space $X$. -/
structure LowerRegular (X : Type*) [δ : ApproachSpace X] where
  /-- Underlying extended-nonnegative function. -/
  toFun : X → ℝ≥0∞
  /-- Proof that `toFun` is lower regular with respect to the approach structure on $X$. -/
  isLowerRegular' : IsLowerRegular δ toFun

namespace LowerRegular

variable {X : Type*} [δ : ApproachSpace X]

/-- Bundled lower regular functions coerce to functions $X \to [0, \infty]$. -/
instance instFunLike : FunLike (LowerRegular X) X ℝ≥0∞ where
  coe := LowerRegular.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[simp] lemma coe_mk (φ : X → ℝ≥0∞) (hφ : IsLowerRegular δ φ) :
    ((mk φ hφ : LowerRegular X) : X → ℝ≥0∞) = φ := rfl

@[simp] lemma toFun_eq_coe (φ : LowerRegular X) : φ.toFun = φ := rfl

lemma coe_inj {φ ψ : LowerRegular X} (h : (φ : X → ℝ≥0∞) = ψ) : φ = ψ := DFunLike.ext' h

lemma coe_injective : Function.Injective ((↑) : LowerRegular X → X → ℝ≥0∞) := DFunLike.coe_injective

@[ext] theorem ext {φ ψ : LowerRegular X} (h : ∀ x : X, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

/-- Every bundled lower regular function is lower regular. -/
theorem isLowerRegular (φ : LowerRegular X) : IsLowerRegular δ φ := φ.isLowerRegular'

@[simp] lemma mk_coe (φ : LowerRegular X) : mk (φ : X → ℝ≥0∞) φ.isLowerRegular = φ := rfl

/-- Pointwise partial order on `LowerRegular X`. -/
instance instPartialOrder : PartialOrder (LowerRegular X) := PartialOrder.lift (⇑) coe_injective

@[simp] lemma le_def {φ ψ : LowerRegular X} : φ ≤ ψ ↔ ∀ x : X, φ x ≤ ψ x := Iff.rfl

@[norm_cast] lemma coe_le_coe {φ ψ : LowerRegular X} : (φ : X → ℝ≥0∞) ≤ ψ ↔ φ ≤ ψ := Iff.rfl

/-- `LowerRegular X` forms a complete lattice under the pointwise order. -/
noncomputable instance instCompleteLattice : CompleteLattice (LowerRegular X) where
  __ := instPartialOrder
  sup φ ψ := mk (⇑φ ⊔ ⇑ψ) (φ.isLowerRegular.max ψ.isLowerRegular)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h1 h2 x := max_le (h1 x) (h2 x)
  inf φ ψ := mk (⇑φ ⊓ ⇑ψ) (φ.isLowerRegular.min ψ.isLowerRegular)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h1 h2 x := le_min (h1 x) (h2 x)
  top := mk ⊤ (isLowerRegular_top δ)
  le_top _ _ := le_top
  bot := mk 0 (isLowerRegular_zero δ)
  bot_le _ _ := zero_le
  sSup S := mk (sSup ((⇑) '' S))
    (isLowerRegular_sSup (by rintro _ ⟨φ, _, rfl⟩; exact φ.isLowerRegular))
  isLUB_sSup _ :=
    ⟨fun _ hφ x ↦ Pi.le_def.mp (le_sSup (Set.mem_image_of_mem (⇑) hφ)) x,
     fun _ hub x ↦ Pi.le_def.mp (sSup_le (by rintro _ ⟨φ, hφ, rfl⟩; exact hub hφ)) x⟩
  sInf S := mk (sSup ((⇑) '' { ψ : LowerRegular X | ∀ φ ∈ S, ψ ≤ φ }))
    (isLowerRegular_sSup (by rintro _ ⟨ψ, _, rfl⟩; exact ψ.isLowerRegular))
  isGLB_sInf S :=
    ⟨fun _ hφ x ↦ Pi.le_def.mp (sSup_le (by rintro _ ⟨ψ, hψ, rfl⟩; exact hψ _ hφ)) x,
     fun lb hlb x ↦ by
       have hmem : (lb : X → ℝ≥0∞) ∈ (⇑) '' { ψ : LowerRegular X | ∀ φ ∈ S, ψ ≤ φ } :=
         ⟨lb, fun _ hφ ↦ hlb hφ, rfl⟩
       exact Pi.le_def.mp (le_sSup hmem) x⟩

/-- In `LowerRegular X`, arbitrary infima are given by `sSup { ψ | ∀ φ ∈ S, ψ ≤ φ }`. -/
theorem sInf_eq_sSup (S : Set (LowerRegular X)) :
    sInf S = sSup { ψ : LowerRegular X | ∀ φ ∈ S, ψ ≤ φ } := rfl

@[simp, norm_cast] lemma coe_bot : ((⊥ : LowerRegular X) : X → ℝ≥0∞) = 0 := rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : LowerRegular X) : X → ℝ≥0∞) = ⊤ := rfl

@[norm_cast] lemma coe_sup (φ ψ : LowerRegular X) :
    ((φ ⊔ ψ : LowerRegular X) : X → ℝ≥0∞) = ⇑φ ⊔ ⇑ψ := rfl

@[simp] lemma sup_apply (φ ψ : LowerRegular X) (x : X) : (φ ⊔ ψ) x = max (φ x) (ψ x) := rfl

@[norm_cast] lemma coe_inf (φ ψ : LowerRegular X) :
    ((φ ⊓ ψ : LowerRegular X) : X → ℝ≥0∞) = ⇑φ ⊓ ⇑ψ := rfl

@[simp] lemma inf_apply (φ ψ : LowerRegular X) (x : X) : (φ ⊓ ψ) x = min (φ x) (ψ x) := rfl

@[norm_cast] lemma coe_sSup (S : Set (LowerRegular X)) :
    ((sSup S : LowerRegular X) : X → ℝ≥0∞) = sSup ((⇑) '' S) := rfl

@[simp] lemma sSup_apply (S : Set (LowerRegular X)) (x : X) : (sSup S) x = ⨆ φ : S, φ.1 x := by
  refine le_antisymm ?_
    (iSup_le fun φ ↦ Pi.le_def.mp (le_sSup (Set.mem_image_of_mem (⇑) φ.2)) x)
  have hle : sSup ((⇑) '' S) ≤ fun y ↦ ⨆ ψ : S, ψ.1 y := by
    refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩ y; exact le_iSup (fun ψ : S ↦ ψ.1 y) ⟨φ, hφ⟩
  exact Pi.le_def.mp hle x

@[simp] lemma iSup_apply {ι : Sort*} (Φ : ι → LowerRegular X) (x : X) :
    (⨆ i : ι, Φ i) x = ⨆ i : ι, Φ i x := by
  rw [iSup, sSup_apply]
  exact le_antisymm (iSup_le (by rintro ⟨_, i, rfl⟩; exact le_iSup (fun j ↦ Φ j x) i))
    (iSup_le fun i ↦ le_iSup (fun φ : Set.range Φ ↦ φ.1 x) ⟨Φ i, i, rfl⟩)

/-- Constant bundled lower regular function. -/
def const (c : ℝ≥0∞) : LowerRegular X := mk (fun _ ↦ c) (isLowerRegular_const δ c)

@[simp] lemma const_apply (c : ℝ≥0∞) (x : X) : (const c : LowerRegular X) x = c := rfl

/-- Right constant addition on `LowerRegular X`. -/
def addConst (φ : LowerRegular X) (r : ℝ≥0∞) : LowerRegular X :=
  mk (fun x ↦ φ x + r) (φ.isLowerRegular.add_const r)

@[simp] lemma addConst_apply (φ : LowerRegular X) (r : ℝ≥0∞) (x : X) :
    φ.addConst r x = φ x + r := rfl

/-- Right truncated constant subtraction on `LowerRegular X`. -/
def subConst (φ : LowerRegular X) (r : ℝ≥0∞) : LowerRegular X :=
  mk (fun x ↦ φ x - r) (φ.isLowerRegular.sub_const r)

@[simp] lemma subConst_apply (φ : LowerRegular X) (r : ℝ≥0∞) (x : X) :
    φ.subConst r x = φ x - r := rfl

/-- On any nonempty approach space, `LowerRegular X` is nontrivial. -/
instance instNontrivial [Nonempty X] : Nontrivial (LowerRegular X) :=
  ⟨⟨⊥, ⊤, fun h ↦ by obtain ⟨x⟩ := ‹Nonempty X›; have hx := DFunLike.congr_fun h x; simp at hx⟩⟩

end LowerRegular

end BundledLowerRegular

section UpperRegularFunctions

variable {X : Type*}

/-- A function $\lambda : X \to [0, \infty]$ on $(X, \delta)$ is *upper regular* if either
$\lambda = \infty_X$ or $\lambda$ is bounded above by some $b \in [0, \infty)$ and
$r - \lambda$ is lower regular for every $r \in [0, \infty]$. -/
def IsUpperRegular {X : Type*} (δ : ApproachSpace X) (lam : X → ℝ≥0∞) : Prop :=
  lam = (fun _ ↦ ⊤) ∨
    (∃ b : ℝ≥0, (∀ x : X, lam x ≤ b) ∧ ∀ r : ℝ≥0∞, IsLowerRegular δ (fun x ↦ r - lam x))

lemma isUpperRegular_def (δ : ApproachSpace X) (lam : X → ℝ≥0∞) :
    IsUpperRegular δ lam = (lam = (fun _ ↦ ⊤) ∨
      (∃ b : ℝ≥0, (∀ x : X, lam x ≤ b) ∧ ∀ r : ℝ≥0∞, IsLowerRegular δ (fun x ↦ r - lam x))) := rfl

@[grind =] lemma isUpperRegular_iff {δ : ApproachSpace X} {lam : X → ℝ≥0∞} :
    IsUpperRegular δ lam ↔ lam = (fun _ ↦ ⊤) ∨
      (∃ b : ℝ≥0, (∀ x : X, lam x ≤ b) ∧ ∀ r : ℝ≥0∞, IsLowerRegular δ (fun x ↦ r - lam x)) :=
  Iff.rfl

/-- `(U1)` (part 1): the constant $\infty$ function is upper regular. -/
theorem isUpperRegular_top (δ : ApproachSpace X) : IsUpperRegular δ (fun _ : X ↦ (⊤ : ℝ≥0∞)) :=
  Or.inl rfl

/-- `(U1)` (part 2): every upper regular function distinct from $\infty_X$ is bounded by a finite
constant $b \in \mathbb{R}_{\ge 0}$. -/
theorem IsUpperRegular.bddAbove_of_ne_top {δ : ApproachSpace X} {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) (hne : lam ≠ fun _ ↦ ⊤) : ∃ b : ℝ≥0, ∀ x : X, lam x ≤ b := by
  rcases hlam with rfl | ⟨b, hb, _⟩
  · exact (hne rfl).elim
  · exact ⟨b, hb⟩

/-- Every upper regular function distinct from $\infty_X$ has finite supremum. -/
theorem IsUpperRegular.iSup_lt_top_of_ne_top {δ : ApproachSpace X} {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) (hne : lam ≠ fun _ ↦ ⊤) : (⨆ x : X, lam x) < ⊤ := by
  obtain ⟨b, hb⟩ := hlam.bddAbove_of_ne_top hne; exact (iSup_le hb).trans_lt ENNReal.coe_lt_top

/-- For every upper regular $\lambda$ and $r \in [0, \infty]$, $r - \lambda$ is lower regular. -/
theorem IsUpperRegular.const_sub_isLowerRegular {δ : ApproachSpace X} {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) (r : ℝ≥0∞) : IsLowerRegular δ (fun x ↦ r - lam x) := by
  rcases hlam with rfl | ⟨_, _, hr⟩
  · simpa only [tsub_eq_zero_of_le le_top] using isLowerRegular_zero δ
  · exact hr r

/-- Every constant function $X \to [0, \infty]$ is upper regular. -/
theorem isUpperRegular_const (δ : ApproachSpace X) (c : ℝ≥0∞) :
    IsUpperRegular δ (fun _ : X ↦ c) := by
  by_cases hc : c = ⊤
  · subst hc; exact isUpperRegular_top δ
  · lift c to ℝ≥0 using hc
    exact Or.inr ⟨c, fun _ ↦ le_rfl, fun r ↦ isLowerRegular_const δ (r - c)⟩

private lemma ennreal_sub_sub_eq_min (r : ℝ≥0∞) (x y : ℝ≥0) :
    r - ((x : ℝ≥0∞) - y) = Min.min r ((r + y) - x) := by
  by_cases hr : r = ⊤
  · subst hr
    rw [ENNReal.top_sub ((tsub_le_self.trans_lt ENNReal.coe_lt_top).ne),
      top_add, ENNReal.top_sub ENNReal.coe_ne_top, min_self]
  lift r to ℝ≥0 using hr
  rw [← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_add, ← ENNReal.coe_sub,
    ← ENNReal.coe_min]
  congr 1
  rcases le_total x y with hle | hle
  · rw [tsub_eq_zero_of_le hle, tsub_zero, min_eq_left
      ((le_tsub_iff_right (hle.trans le_add_self)).mpr (add_le_add le_rfl hle))]
  · rw [min_eq_right (tsub_le_iff_right.mpr (add_le_add le_rfl hle))]
    rcases le_total (x - y) r with hxr | hxr
    · rw [← NNReal.coe_inj, NNReal.coe_sub hxr, NNReal.coe_sub hle,
        NNReal.coe_sub (tsub_le_iff_right.mp hxr), NNReal.coe_add]; ring
    · have hrxy : r + y ≤ x := by
        have := add_le_add hxr (le_refl y); rwa [tsub_add_cancel_of_le hle] at this
      rw [tsub_eq_zero_of_le hxr, tsub_eq_zero_of_le hrxy]

/-- Complementary dualization: if $b \neq \infty$ and $\varphi$ is lower regular, then
$x \mapsto b - \varphi(x)$ is upper regular. -/
theorem IsLowerRegular.const_sub_isUpperRegular {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    {b : ℝ≥0∞} (hb : b ≠ ⊤) (hφ : IsLowerRegular δ φ) :
    IsUpperRegular δ (fun x ↦ b - φ x) := by
  lift b to ℝ≥0 using hb
  refine Or.inr ⟨b, fun _ ↦ tsub_le_self, fun r ↦ ?_⟩
  have heq : (fun x ↦ r - ((b : ℝ≥0∞) - φ x)) =
      fun x ↦ Min.min r ((φ x + r) - (b : ℝ≥0∞)) := by
    funext x; rcases le_total (b : ℝ≥0∞) (φ x) with hle | hle
    · rw [tsub_eq_zero_of_le hle, tsub_zero, min_eq_left]
      by_cases hx : φ x = ⊤
      · rw [hx, top_add, ENNReal.top_sub ENNReal.coe_ne_top]; exact le_top
      · lift φ x to ℝ≥0 using hx with a ha
        by_cases hr : r = ⊤
        · subst hr; rw [add_top, ENNReal.top_sub ENNReal.coe_ne_top]
        · lift r to ℝ≥0 using hr; have hba : b ≤ a := ENNReal.coe_le_coe.mp hle
          have hle2 : r ≤ (a + r) - b := by
            rw [add_comm a r, le_tsub_iff_right (hba.trans le_add_self)]
            exact add_le_add le_rfl hba
          exact_mod_cast hle2
    · lift φ x to ℝ≥0 using (hle.trans_lt ENNReal.coe_lt_top).ne with a ha
      rw [add_comm (a : ℝ≥0∞) r]; exact ennreal_sub_sub_eq_min r b a
  rw [heq]; exact (isLowerRegular_const δ r).min ((hφ.add_const r).sub_const b)

/-- Characterization of upper regularity via the finite supremum complement
$\big(\sup_y \lambda(y)\big) - \lambda$. -/
theorem isUpperRegular_iff_iSup_lt_top {δ : ApproachSpace X} {lam : X → ℝ≥0∞} :
    IsUpperRegular δ lam ↔ lam = (fun _ ↦ ⊤) ∨
      (BddAbove (Set.range lam) ∧ (⨆ x : X, lam x) < ⊤ ∧
        IsLowerRegular δ (fun x ↦ (⨆ y : X, lam y) - lam x)) := by
  constructor
  · rintro (rfl | ⟨b, hb, hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨OrderTop.bddAbove _, (iSup_le hb).trans_lt ENNReal.coe_lt_top, hr _⟩
  · rintro (rfl | ⟨_, hlt, hlr⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨(⨆ y : X, lam y).toNNReal, fun x ↦ ?_, fun r ↦ ?_⟩
      · rw [ENNReal.coe_toNNReal hlt.ne]; exact le_iSup lam x
      · let s : ℝ≥0∞ := ⨆ y : X, lam y
        change IsLowerRegular δ (fun x ↦ r - lam x); have hs_lt : s < ⊤ := hlt
        rcases le_total r s with hrs | hsr
        · have heq : (fun x ↦ r - lam x) = fun x ↦ (s - lam x) - (s - r) := by
            funext x; have hxs : lam x ≤ s := le_iSup lam x
            lift s to ℝ≥0 using hs_lt.ne with s₀ hs₀
            lift r to ℝ≥0 using (hrs.trans_lt hs_lt).ne with r₀ hr₀
            lift lam x to ℝ≥0 using (hxs.trans_lt hs_lt).ne with l₀ hl₀
            rw [← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_sub]
            congr 1; have hr' : r₀ ≤ s₀ := ENNReal.coe_le_coe.mp hrs
            have hx' : l₀ ≤ s₀ := ENNReal.coe_le_coe.mp hxs
            rcases le_total l₀ r₀ with hl | hl
            · rw [← NNReal.coe_inj, NNReal.coe_sub hl,
                NNReal.coe_sub (tsub_le_tsub_left hl s₀), NNReal.coe_sub hx', NNReal.coe_sub hr']
              ring
            · rw [tsub_eq_zero_of_le hl, tsub_eq_zero_of_le (tsub_le_tsub_left hl s₀)]
          rw [heq]; exact hlr.sub_const (s - r)
        · have heq : (fun x ↦ r - lam x) = fun x ↦ (s - lam x) + (r - s) := by
            funext x; have hxs : lam x ≤ s := le_iSup lam x
            by_cases hr : r = ⊤
            · subst hr; rw [ENNReal.top_sub (hxs.trans_lt hs_lt).ne, ENNReal.top_sub hs_lt.ne,
                add_top]
            · lift r to ℝ≥0 using hr with r₀ hr₀
              lift s to ℝ≥0 using hs_lt.ne with s₀ hs₀
              lift lam x to ℝ≥0 using (hxs.trans_lt hs_lt).ne with l₀ hl₀
              rw [← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_add]
              congr 1; rw [add_comm (s₀ - l₀)]
              exact (tsub_add_tsub_cancel (ENNReal.coe_le_coe.mp hsr)
                (ENNReal.coe_le_coe.mp hxs)).symm
          rw [heq]; exact hlr.add_const (r - s)

/-- `(U2)`: arbitrary pointwise `⨅` of upper regular functions is upper regular. -/
theorem isUpperRegular_iInf {ι : Sort*} {δ : ApproachSpace X} {Λ : ι → X → ℝ≥0∞}
    (hΛ : ∀ i : ι, IsUpperRegular δ (Λ i)) : IsUpperRegular δ (⨅ i : ι, Λ i) := by
  by_cases hall : ∀ i : ι, Λ i = fun _ ↦ ⊤
  · rw [show (⨅ i : ι, Λ i) = fun _ ↦ ⊤ by funext x; rw [iInf_apply]; simp [hall]]
    exact isUpperRegular_top δ
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    obtain ⟨b, hb⟩ := (hΛ i₀).bddAbove_of_ne_top hi₀
    refine Or.inr ⟨b, fun x ↦ (by rw [iInf_apply]; exact (iInf_le _ i₀).trans (hb x)), fun r ↦ ?_⟩
    have : Nonempty ι := ⟨i₀⟩
    rw [show (fun x ↦ r - (⨅ i : ι, Λ i) x) = fun x ↦ ⨆ i : ι, (r - Λ i x) from
      funext fun x ↦ by rw [iInf_apply, ENNReal.sub_iInf]]
    exact isLowerRegular_iSup_apply fun i ↦ (hΛ i).const_sub_isLowerRegular r

/-- Explicit-function pointwise `⨅` of upper regular functions is upper regular. -/
theorem isUpperRegular_iInf_apply {ι : Sort*} {δ : ApproachSpace X} {Λ : ι → X → ℝ≥0∞}
    (hΛ : ∀ i : ι, IsUpperRegular δ (Λ i)) : IsUpperRegular δ (fun x ↦ ⨅ i : ι, Λ i x) := by
  simpa only [← iInf_apply] using isUpperRegular_iInf hΛ

/-- Pointwise `sInf` of a set of upper regular functions is upper regular. -/
theorem isUpperRegular_sInf {δ : ApproachSpace X} {S : Set (X → ℝ≥0∞)}
    (hS : ∀ lam ∈ S, IsUpperRegular δ lam) : IsUpperRegular δ (sInf S) := by
  rw [sInf_eq_iInf]; exact isUpperRegular_iInf fun lam ↦ isUpperRegular_iInf fun hlam ↦ hS lam hlam

/-- Pointwise binary minimum of two upper regular functions is upper regular. -/
theorem IsUpperRegular.min {δ : ApproachSpace X} {lam₁ lam₂ : X → ℝ≥0∞}
    (h₁ : IsUpperRegular δ lam₁) (h₂ : IsUpperRegular δ lam₂) :
    IsUpperRegular δ (fun x ↦ Min.min (lam₁ x) (lam₂ x)) := by
  have h : (fun x ↦ Min.min (lam₁ x) (lam₂ x)) =
      fun x ↦ ⨅ b : Bool, bif b then lam₁ x else lam₂ x := by
    funext x; rw [iInf_bool_eq]; rfl
  rw [h]; refine isUpperRegular_iInf_apply fun b ↦ ?_; cases b <;> assumption

/-- `(U3)`: pointwise binary maximum of two upper regular functions is upper regular. -/
theorem IsUpperRegular.max {δ : ApproachSpace X} {lam₁ lam₂ : X → ℝ≥0∞}
    (h₁ : IsUpperRegular δ lam₁) (h₂ : IsUpperRegular δ lam₂) :
    IsUpperRegular δ (fun x ↦ Max.max (lam₁ x) (lam₂ x)) := by
  by_cases htop₁ : lam₁ = fun _ ↦ ⊤
  · subst htop₁; rw [show (fun x ↦ Max.max (⊤ : ℝ≥0∞) (lam₂ x)) = fun _ ↦ ⊤ from
      funext fun _ ↦ max_eq_left le_top]; exact isUpperRegular_top δ
  by_cases htop₂ : lam₂ = fun _ ↦ ⊤
  · subst htop₂; rw [show (fun x ↦ Max.max (lam₁ x) (⊤ : ℝ≥0∞)) = fun _ ↦ ⊤ from
      funext fun _ ↦ max_eq_right le_top]; exact isUpperRegular_top δ
  obtain ⟨b₁, hb₁⟩ := h₁.bddAbove_of_ne_top htop₁
  obtain ⟨b₂, hb₂⟩ := h₂.bddAbove_of_ne_top htop₂
  refine Or.inr ⟨Max.max b₁ b₂, fun x ↦ max_le
    ((hb₁ x).trans (ENNReal.coe_le_coe.mpr (le_max_left b₁ b₂)))
    ((hb₂ x).trans (ENNReal.coe_le_coe.mpr (le_max_right b₁ b₂))), fun r ↦ ?_⟩
  have heq : (fun x ↦ r - Max.max (lam₁ x) (lam₂ x)) =
      fun x ↦ Min.min (r - lam₁ x) (r - lam₂ x) := by
    funext x; rcases le_total (lam₁ x) (lam₂ x) with hle | hle
    · rw [max_eq_right hle, min_eq_right (tsub_le_tsub_left hle r)]
    · rw [max_eq_left hle, min_eq_left (tsub_le_tsub_left hle r)]
  rw [heq]; exact (h₁.const_sub_isLowerRegular r).min (h₂.const_sub_isLowerRegular r)

/-- `(U4)` (addition): upper regular functions are closed under adding a constant on the right. -/
theorem IsUpperRegular.add_const {δ : ApproachSpace X} {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) (c : ℝ≥0∞) : IsUpperRegular δ (fun x ↦ lam x + c) := by
  by_cases hc : c = ⊤
  · subst hc; simpa only [add_top] using isUpperRegular_top δ
  by_cases htop : lam = fun _ ↦ ⊤
  · subst htop; simpa only [top_add] using isUpperRegular_top δ
  obtain ⟨b, hb⟩ := hlam.bddAbove_of_ne_top htop; lift c to ℝ≥0 using hc
  refine Or.inr ⟨b + c, fun x ↦ (by exact_mod_cast add_le_add (hb x) le_rfl), fun r ↦ ?_⟩
  rw [show (fun x ↦ r - (lam x + (c : ℝ≥0∞))) = fun x ↦ (r - (c : ℝ≥0∞)) - lam x from
    funext fun x ↦ by rw [add_comm (lam x) (c : ℝ≥0∞), ← tsub_tsub]]
  exact hlam.const_sub_isLowerRegular (r - c)

/-- Upper regular functions are closed under adding a constant on the left. -/
theorem IsUpperRegular.const_add {δ : ApproachSpace X} {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) (c : ℝ≥0∞) : IsUpperRegular δ (fun x ↦ c + lam x) := by
  simpa only [add_comm c] using hlam.add_const c

/-- `(U4)` (subtraction): upper regular functions are closed under truncated subtraction of a
constant on the right. -/
theorem IsUpperRegular.sub_const {δ : ApproachSpace X} {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) (c : ℝ≥0∞) : IsUpperRegular δ (fun x ↦ lam x - c) := by
  by_cases htop : lam = fun _ ↦ ⊤
  · subst htop; by_cases hc : c = ⊤
    · subst hc; simpa only [tsub_self] using isUpperRegular_const δ 0
    · rw [show (fun _ : X ↦ (⊤ : ℝ≥0∞) - c) = fun _ ↦ ⊤ from funext fun _ ↦ ENNReal.top_sub hc]
      exact isUpperRegular_top δ
  obtain ⟨b, hb⟩ := hlam.bddAbove_of_ne_top htop
  by_cases hc : c = ⊤
  · subst hc
    rw [show (fun x ↦ lam x - (⊤ : ℝ≥0∞)) = fun _ ↦ 0 from
      funext fun _ ↦ tsub_eq_zero_of_le le_top]; exact isUpperRegular_const δ 0
  lift c to ℝ≥0 using hc with c₀ hc₀
  refine Or.inr ⟨b, fun x ↦ tsub_le_self.trans (hb x), fun r ↦ ?_⟩
  have heq : (fun x ↦ r - (lam x - (c₀ : ℝ≥0∞))) =
      fun x ↦ Min.min r ((r + (c₀ : ℝ≥0∞)) - lam x) := by
    funext x; lift lam x to ℝ≥0 using ((hb x).trans_lt ENNReal.coe_lt_top).ne with l₀ hl₀
    exact ennreal_sub_sub_eq_min r l₀ c₀
  rw [heq]; exact (isLowerRegular_const δ r).min (hlam.const_sub_isLowerRegular (r + c₀))

/-- Every lower regular function frame containing all functions $r - \lambda$ with $\lambda$ upper
regular contains every lower regular function. -/
theorem isLowerRegular_subset_of_isLowerRegularFrame {δ : ApproachSpace X}
    {L : Set (X → ℝ≥0∞)} (hL : IsLowerRegularFrame L)
    (hgen : { φ : X → ℝ≥0∞ | ∃ (r : ℝ≥0∞) (lam : X → ℝ≥0∞),
      IsUpperRegular δ lam ∧ φ = fun x ↦ r - lam x } ⊆ L) :
    { φ : X → ℝ≥0∞ | IsLowerRegular δ φ } ⊆ L := by
  intro φ hφ
  have hmem : ∀ n : ℕ, (fun x ↦ min (n : ℝ≥0∞) (φ x)) ∈ L := fun n ↦ by
    have hlam := ((isLowerRegular_const δ (n : ℝ≥0∞)).min hφ).const_sub_isUpperRegular
      (ENNReal.natCast_ne_top n)
    have heq : (fun x ↦ (n : ℝ≥0∞) - ((n : ℝ≥0∞) - min (n : ℝ≥0∞) (φ x))) =
        fun x ↦ min (n : ℝ≥0∞) (φ x) :=
      funext fun x ↦ ENNReal.sub_sub_cancel (ENNReal.natCast_ne_top n) (min_le_left _ _)
    rw [← heq]; exact hgen ⟨(n : ℝ≥0∞), _, hlam, rfl⟩
  have hsup : φ = fun x ↦ ⨆ n : ℕ, min (n : ℝ≥0∞) (φ x) := by
    funext x; refine le_antisymm ?_ (iSup_le fun _ ↦ min_le_right _ _)
    by_cases htop : φ x = ⊤
    · rw [htop]; simp only [le_top, min_eq_left, ENNReal.iSup_natCast]
    · lift φ x to ℝ≥0 using htop with a ha; obtain ⟨n, hn⟩ := exists_nat_ge a
      exact le_iSup_of_le n (by rw [min_eq_right (by exact_mod_cast hn : (a : ℝ≥0∞) ≤ n)])
  rw [hsup]; exact hL.iSup_apply_mem hmem

/-- `{ φ | IsLowerRegular δ φ }` is the smallest lower regular function frame containing
`{ fun x ↦ r - lam x | IsUpperRegular δ lam }`. -/
theorem lowerRegular_eq_generate (δ : ApproachSpace X) :
    sInter { L : Set (X → ℝ≥0∞) | IsLowerRegularFrame L ∧
      { φ : X → ℝ≥0∞ | ∃ (r : ℝ≥0∞) (lam : X → ℝ≥0∞),
        IsUpperRegular δ lam ∧ φ = fun x ↦ r - lam x } ⊆ L } =
      { φ : X → ℝ≥0∞ | IsLowerRegular δ φ } := by
  refine le_antisymm ?_ (subset_sInter fun L ⟨hL, hSL⟩ ↦
    isLowerRegular_subset_of_isLowerRegularFrame hL hSL)
  refine sInter_subset_of_mem ⟨isLowerRegularFrame_lowerRegular δ, ?_⟩
  rintro _ ⟨r, lam, hlam, rfl⟩; exact hlam.const_sub_isLowerRegular r

end UpperRegularFunctions

section BundledUpperRegular

/-- Bundled upper regular functions $X \to [0, \infty]$ on an approach space $X$. -/
structure UpperRegular (X : Type*) [δ : ApproachSpace X] where
  /-- Underlying extended-nonnegative function. -/
  toFun : X → ℝ≥0∞
  /-- Proof that `toFun` is upper regular with respect to the approach structure on $X$. -/
  isUpperRegular' : IsUpperRegular δ toFun

namespace UpperRegular

variable {X : Type*} [δ : ApproachSpace X]

/-- Bundled upper regular functions coerce to functions $X \to [0, \infty]$. -/
instance instFunLike : FunLike (UpperRegular X) X ℝ≥0∞ where
  coe := UpperRegular.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[simp] lemma coe_mk (lam : X → ℝ≥0∞) (hlam : IsUpperRegular δ lam) :
    ((mk lam hlam : UpperRegular X) : X → ℝ≥0∞) = lam := rfl

@[simp] lemma toFun_eq_coe (μ : UpperRegular X) : μ.toFun = μ := rfl

lemma coe_inj {μ ν : UpperRegular X} (h : (μ : X → ℝ≥0∞) = ν) : μ = ν := DFunLike.ext' h

lemma coe_injective : Function.Injective ((↑) : UpperRegular X → X → ℝ≥0∞) := DFunLike.coe_injective

@[ext] theorem ext {μ ν : UpperRegular X} (h : ∀ x : X, μ x = ν x) : μ = ν := DFunLike.ext μ ν h

/-- Every bundled upper regular function is upper regular. -/
theorem isUpperRegular (μ : UpperRegular X) : IsUpperRegular δ μ := μ.isUpperRegular'

@[simp] lemma mk_coe (μ : UpperRegular X) : mk (μ : X → ℝ≥0∞) μ.isUpperRegular = μ := rfl

/-- Pointwise partial order on `UpperRegular X`. -/
instance instPartialOrder : PartialOrder (UpperRegular X) := PartialOrder.lift (⇑) coe_injective

@[simp] lemma le_def {μ ν : UpperRegular X} : μ ≤ ν ↔ ∀ x : X, μ x ≤ ν x := Iff.rfl

@[norm_cast] lemma coe_le_coe {μ ν : UpperRegular X} : (μ : X → ℝ≥0∞) ≤ ν ↔ μ ≤ ν := Iff.rfl

/-- `UpperRegular X` forms a complete lattice under the pointwise order. -/
noncomputable instance instCompleteLattice : CompleteLattice (UpperRegular X) where
  __ := instPartialOrder
  sup μ ν := mk (⇑μ ⊔ ⇑ν) (μ.isUpperRegular.max ν.isUpperRegular)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h1 h2 x := max_le (h1 x) (h2 x)
  inf μ ν := mk (⇑μ ⊓ ⇑ν) (μ.isUpperRegular.min ν.isUpperRegular)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h1 h2 x := le_min (h1 x) (h2 x)
  top := mk ⊤ (isUpperRegular_top δ)
  le_top _ _ := le_top
  bot := mk 0 (isUpperRegular_const δ 0)
  bot_le _ _ := zero_le
  sInf S := mk (sInf ((⇑) '' S))
    (isUpperRegular_sInf (by rintro _ ⟨μ, _, rfl⟩; exact μ.isUpperRegular))
  isGLB_sInf _ :=
    ⟨fun _ hμ x ↦ Pi.le_def.mp (sInf_le (Set.mem_image_of_mem (⇑) hμ)) x,
     fun _ hlb x ↦ Pi.le_def.mp (le_sInf (by rintro _ ⟨μ, hμ, rfl⟩; exact hlb hμ)) x⟩
  sSup S := mk (sInf ((⇑) '' { ν : UpperRegular X | ∀ μ ∈ S, μ ≤ ν }))
    (isUpperRegular_sInf (by rintro _ ⟨ν, _, rfl⟩; exact ν.isUpperRegular))
  isLUB_sSup S :=
    ⟨fun _ hμ x ↦ Pi.le_def.mp (le_sInf (by rintro _ ⟨ν, hν, rfl⟩; exact hν _ hμ)) x,
     fun ub hub x ↦ by
       have hmem : (ub : X → ℝ≥0∞) ∈ (⇑) '' { ν : UpperRegular X | ∀ μ ∈ S, μ ≤ ν } :=
         ⟨ub, fun _ hμ ↦ hub hμ, rfl⟩
       exact Pi.le_def.mp (sInf_le hmem) x⟩

/-- In `UpperRegular X`, arbitrary suprema are given by `sInf { ν | ∀ μ ∈ S, μ ≤ ν }`. -/
theorem sSup_eq_sInf (S : Set (UpperRegular X)) :
    sSup S = sInf { ν : UpperRegular X | ∀ μ ∈ S, μ ≤ ν } := rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : UpperRegular X) : X → ℝ≥0∞) = ⊤ := rfl

@[simp, norm_cast] lemma coe_bot : ((⊥ : UpperRegular X) : X → ℝ≥0∞) = 0 := rfl

@[norm_cast] lemma coe_inf (μ ν : UpperRegular X) :
    ((μ ⊓ ν : UpperRegular X) : X → ℝ≥0∞) = ⇑μ ⊓ ⇑ν := rfl

@[simp] lemma inf_apply (μ ν : UpperRegular X) (x : X) : (μ ⊓ ν) x = min (μ x) (ν x) := rfl

@[norm_cast] lemma coe_sup (μ ν : UpperRegular X) :
    ((μ ⊔ ν : UpperRegular X) : X → ℝ≥0∞) = ⇑μ ⊔ ⇑ν := rfl

@[simp] lemma sup_apply (μ ν : UpperRegular X) (x : X) : (μ ⊔ ν) x = max (μ x) (ν x) := rfl

@[norm_cast] lemma coe_sInf (S : Set (UpperRegular X)) :
    ((sInf S : UpperRegular X) : X → ℝ≥0∞) = sInf ((⇑) '' S) := rfl

@[simp] lemma sInf_apply (S : Set (UpperRegular X)) (x : X) : (sInf S) x = ⨅ μ : S, μ.1 x := by
  refine le_antisymm
    (le_iInf fun μ ↦ Pi.le_def.mp (sInf_le (Set.mem_image_of_mem (⇑) μ.2)) x) ?_
  have hle : (fun y ↦ ⨅ ν : S, ν.1 y) ≤ sInf ((⇑) '' S) := by
    refine le_sInf ?_; rintro _ ⟨μ, hμ, rfl⟩ y; exact iInf_le (fun ν : S ↦ ν.1 y) ⟨μ, hμ⟩
  exact Pi.le_def.mp hle x

@[simp] lemma iInf_apply {ι : Sort*} (Λ : ι → UpperRegular X) (x : X) :
    (⨅ i : ι, Λ i) x = ⨅ i : ι, Λ i x := by
  rw [iInf, sInf_apply]
  refine le_antisymm (le_iInf fun i ↦ iInf_le (fun μ : Set.range Λ ↦ μ.1 x) ⟨Λ i, i, rfl⟩) ?_
  refine le_iInf ?_; rintro ⟨_, i, rfl⟩; exact iInf_le (fun j ↦ Λ j x) i

/-- Constant bundled upper regular function. -/
def const (c : ℝ≥0∞) : UpperRegular X := mk (fun _ ↦ c) (isUpperRegular_const δ c)

@[simp] lemma const_apply (c : ℝ≥0∞) (x : X) : (const c : UpperRegular X) x = c := rfl

/-- Right constant addition on `UpperRegular X`. -/
def addConst (μ : UpperRegular X) (r : ℝ≥0∞) : UpperRegular X :=
  mk (fun x ↦ μ x + r) (μ.isUpperRegular.add_const r)

@[simp] lemma addConst_apply (μ : UpperRegular X) (r : ℝ≥0∞) (x : X) :
    μ.addConst r x = μ x + r := rfl

/-- Right truncated constant subtraction on `UpperRegular X`. -/
def subConst (μ : UpperRegular X) (r : ℝ≥0∞) : UpperRegular X :=
  mk (fun x ↦ μ x - r) (μ.isUpperRegular.sub_const r)

@[simp] lemma subConst_apply (μ : UpperRegular X) (r : ℝ≥0∞) (x : X) :
    μ.subConst r x = μ x - r := rfl

/-- On any nonempty approach space, `UpperRegular X` is nontrivial. -/
instance instNontrivial [Nonempty X] : Nontrivial (UpperRegular X) :=
  ⟨⟨⊥, ⊤, fun h ↦ by obtain ⟨x⟩ := ‹Nonempty X›; have hx := DFunLike.congr_fun h x; simp at hx⟩⟩

end UpperRegular

end BundledUpperRegular

section ContractionsAndSubspace

/-- A map $f : (X, \delta_X) \to (Y, \delta_Y)$ between approach spaces is a contraction iff
pullback along $f$ preserves lower regular functions. -/
theorem isContraction_iff_forall_isLowerRegular {X Y : Type*}
    {δX : ApproachSpace X} {δY : ApproachSpace Y} {f : X → Y} :
    IsContraction[δX, δY] f ↔
      ∀ φ : Y → ℝ≥0∞, IsLowerRegular δY φ → IsLowerRegular δX (φ ∘ f) := by
  constructor
  · exact fun hf φ hφ ↦ hφ.comp hf
  · intro h x A; rcases A.eq_empty_or_nonempty with rfl | hA
    · simp only [Set.image_empty, δX.appDist_empty, δY.appDist_empty, le_refl]
    · have hφ := h (fun y ↦ δY.appDist y (f '' A)) (isLowerRegular_appDist_set δY (f '' A))
      have hs : sSup (((fun y ↦ δY.appDist y (f '' A)) ∘ f) '' A) = 0 := by
        rw [← nonpos_iff_eq_zero]; exact sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact
          (δY.appDist_eq_zero_of_mem (Set.mem_image_of_mem f ha)).le)
      have hle := hφ.le_add_sSup x hA; dsimp only [Function.comp_apply] at hle
      rwa [hs, add_zero] at hle

/-- A map $f : (X, \delta_X) \to (Y, \delta_Y)$ between approach spaces is a contraction iff
pullback along $f$ preserves upper regular functions. -/
theorem isContraction_iff_forall_isUpperRegular {X Y : Type*}
    {δX : ApproachSpace X} {δY : ApproachSpace Y} {f : X → Y} :
    IsContraction[δX, δY] f ↔
      ∀ lam : Y → ℝ≥0∞, IsUpperRegular δY lam → IsUpperRegular δX (lam ∘ f) := by
  constructor
  · intro hf lam hlam; rcases hlam with rfl | ⟨b, hb, hr⟩
    · exact isUpperRegular_top δX
    · exact Or.inr ⟨b, fun x ↦ hb (f x), fun r ↦ (hr r).comp hf⟩
  · intro h; rw [isContraction_iff_forall_isLowerRegular]
    let L : Set (Y → ℝ≥0∞) := { φ : Y → ℝ≥0∞ | IsLowerRegular δX (φ ∘ f) }
    have hL : IsLowerRegularFrame L :=
      { sSup_mem := fun S hS ↦ by
          change IsLowerRegular δX ((sSup S) ∘ f)
          have hcomp : (sSup S) ∘ f = fun x ↦ ⨆ φ : S, φ.1 (f x) := by
            funext x; refine le_antisymm ?_ (iSup_le fun φ ↦ Pi.le_def.mp (le_sSup φ.2) (f x))
            exact Pi.le_def.mp (sSup_le (fun φ hφ y ↦ le_iSup (fun ψ : S ↦ ψ.1 y) ⟨φ, hφ⟩) :
              sSup S ≤ fun y ↦ ⨆ ψ : S, ψ.1 y) (f x)
          rw [hcomp]; exact isLowerRegular_iSup_apply fun φ ↦ hS φ.2
        min_mem := fun _ hφ _ hψ ↦ hφ.min hψ
        add_const_mem := fun _ hφ r ↦ hφ.add_const r
        sub_const_mem := fun _ hφ r ↦ hφ.sub_const r }
    have hgen : { φ : Y → ℝ≥0∞ | ∃ (r : ℝ≥0∞) (lam : Y → ℝ≥0∞),
        IsUpperRegular δY lam ∧ φ = fun y ↦ r - lam y } ⊆ L := by
      rintro _ ⟨r, lam, hlam, rfl⟩; exact (h lam hlam).const_sub_isLowerRegular r
    exact fun _ hφ ↦ isLowerRegular_subset_of_isLowerRegularFrame hL hgen hφ

/-- A function $\varphi : A \to [0, \infty]$ on a subspace $(A, \delta|_A)$ is lower regular iff
it is the restriction of a lower regular function on $(X, \delta)$. -/
theorem isLowerRegular_subspace_iff {X : Type*} {δ : ApproachSpace X} {A : Set X}
    {φ : A → ℝ≥0∞} :
    IsLowerRegular (subspace δ A) φ ↔
      ∃ ψ : X → ℝ≥0∞, IsLowerRegular δ ψ ∧ ∀ a : A, ψ a.1 = φ a := by
  constructor
  · intro hφ
    exact iSup_mem_frame_eq (isLowerRegularFrame_lowerRegular δ) Subtype.val φ
      (fun S x ↦ δ.appDist x (Subtype.val '' S))
      (fun S ↦ isLowerRegular_appDist_set δ (Subtype.val '' S))
      (fun x ↦ by rw [Set.image_empty, δ.appDist_empty])
      (fun S a ha ↦ δ.appDist_eq_zero_of_mem (Set.mem_image_of_mem Subtype.val ha))
      (fun a S hS ↦ by simpa only [subspace_appDist] using hφ.le_add_sSup a hS)
  · rintro ⟨ψ, hψ, heq⟩
    exact (funext heq : ψ ∘ Subtype.val = φ) ▸ hψ.comp (isContraction_subtype_val δ A)

end ContractionsAndSubspace

section SpecializationAndSaturation

variable {X : Type*}

/-- The *specialization Lawvere metric* $d_\delta(x, y) = \delta(x, \{y\})$ of $(X, \delta)$. -/
def specMetric {X : Type*} (δ : ApproachSpace X) (x y : X) : ℝ≥0∞ := δ.appDist x {y}

lemma specMetric_def (δ : ApproachSpace X) : specMetric δ = fun x y ↦ δ.appDist x {y} := rfl

@[simp, grind =] lemma specMetric_apply (δ : ApproachSpace X) (x y : X) :
    specMetric δ x y = δ.appDist x {y} := rfl

/-- `ApproachSpace.specMetric δ` is a Lawvere metric on $X$. -/
theorem isLawvereMetric_specMetric (δ : ApproachSpace X) :
    LawvereMetric.IsLawvereMetric (specMetric δ) where
  self := δ.appDist_singleton
  triangle x y z := (δ.appDist_singleton_triangle x y z).trans_eq (add_comm _ _)

/-- Every lower regular function on $(X, \delta)$ is a weight of `(X, specMetric δ)`. -/
theorem IsLowerRegular.isWeight_specMetric {δ : ApproachSpace X} {φ : X → ℝ≥0∞}
    (hφ : IsLowerRegular δ φ) : LawvereMetric.IsWeight (specMetric δ) φ := fun x y ↦ by
  simpa only [specMetric_apply, Set.image_singleton, sSup_singleton, add_comm] using
    hφ.le_add_sSup x (Set.singleton_nonempty y)

/-- Every upper regular function on $(X, \delta)$ is a coweight of `(X, specMetric δ)`. -/
theorem IsUpperRegular.isCoweight_specMetric {δ : ApproachSpace X} {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) : LawvereMetric.IsCoweight (specMetric δ) lam := by
  rcases hlam with rfl | ⟨b, hb, hr⟩
  · intro _ _; simp
  · intro x y
    have hw := (hr b).isWeight_specMetric x y
    have h1 : (b : ℝ≥0∞) + lam y ≤
        (((b : ℝ≥0∞) - lam y) + lam y) + (lam x + δ.appDist x {y}) :=
      (add_le_add (tsub_le_iff_right.mp hw) le_rfl).trans_eq (by ac_rfl)
    rw [tsub_add_cancel_of_le (hb y)] at h1
    exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).mp h1

/-- A function $\theta : X \to [0, \infty]$ is *saturated* if it is a coweight of $d_\delta$. -/
def IsSaturated {X : Type*} (δ : ApproachSpace X) (θ : X → ℝ≥0∞) : Prop :=
  LawvereMetric.IsCoweight (specMetric δ) θ

lemma isSaturated_def (δ : ApproachSpace X) (θ : X → ℝ≥0∞) :
    IsSaturated δ θ = LawvereMetric.IsCoweight (specMetric δ) θ := rfl

@[grind =] lemma isSaturated_iff {δ : ApproachSpace X} {θ : X → ℝ≥0∞} :
    IsSaturated δ θ ↔ LawvereMetric.IsCoweight (specMetric δ) θ := Iff.rfl

/-- Explicit pointwise inequality characterization of `ApproachSpace.IsSaturated`. -/
@[simp, grind =] lemma isSaturated_iff_le_add {δ : ApproachSpace X} {θ : X → ℝ≥0∞} :
    IsSaturated δ θ ↔ ∀ x y : X, θ y ≤ θ x + δ.appDist x {y} := by
  simp only [isSaturated_iff, LawvereMetric.isCoweight_iff, specMetric_apply]

/-- The *saturation* $\uparrow\theta$ of $\theta : X \to [0, \infty]$, given by the pointwise
supremum of all upper regular functions bounded above by $\theta$. -/
noncomputable def saturation {X : Type*} (δ : ApproachSpace X) (θ : X → ℝ≥0∞) (x : X) :
    ℝ≥0∞ :=
  ⨆ lam : { lam : X → ℝ≥0∞ // IsUpperRegular δ lam ∧ lam ≤ θ }, lam.1 x

lemma saturation_def (δ : ApproachSpace X) (θ : X → ℝ≥0∞) (x : X) :
    saturation δ θ x =
      ⨆ lam : { lam : X → ℝ≥0∞ // IsUpperRegular δ lam ∧ lam ≤ θ }, lam.1 x := rfl

/-- The saturation $\uparrow\theta$ is bounded above by $\theta$. -/
theorem saturation_le (δ : ApproachSpace X) (θ : X → ℝ≥0∞) : saturation δ θ ≤ θ :=
  fun _ ↦ iSup_le fun lam ↦ lam.2.2 _

/-- Any upper regular function $\lambda \le \theta$ is bounded above by $\uparrow\theta$. -/
theorem le_saturation_of_isUpperRegular {δ : ApproachSpace X} {θ lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) (hle : lam ≤ θ) : lam ≤ saturation δ θ := fun x ↦
  le_iSup (fun μ : { μ : X → ℝ≥0∞ // IsUpperRegular δ μ ∧ μ ≤ θ } ↦ μ.1 x) ⟨lam, hlam, hle⟩

/-- Monotonicity of `ApproachSpace.saturation`. -/
theorem saturation_mono {δ : ApproachSpace X} {θ₁ θ₂ : X → ℝ≥0∞} (h : θ₁ ≤ θ₂) :
    saturation δ θ₁ ≤ saturation δ θ₂ :=
  fun _ ↦ iSup_le fun lam ↦ le_saturation_of_isUpperRegular lam.2.1 (lam.2.2.trans h) _

/-- The saturation $\uparrow\theta$ of any function $\theta$ is saturated. -/
theorem isSaturated_saturation (δ : ApproachSpace X) (θ : X → ℝ≥0∞) :
    IsSaturated δ (saturation δ θ) :=
  LawvereMetric.isCoweight_iSup_apply fun lam ↦ lam.2.1.isCoweight_specMetric

/-- A function $\theta : X \to [0, \infty]$ is saturated iff $\uparrow\theta = \theta$. -/
theorem isSaturated_iff_saturation_eq {δ : ApproachSpace X} {θ : X → ℝ≥0∞} :
    IsSaturated δ θ ↔ saturation δ θ = θ := by
  constructor
  · intro hθ; refine le_antisymm (saturation_le δ θ) fun x ↦ le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨r', hrr', hr'⟩ := exists_between hr
    let lam : X → ℝ≥0∞ := fun y ↦ r' - δ.appDist y {x}
    have hlam_ur : IsUpperRegular δ lam :=
      (isLowerRegular_appDist_singleton δ x).const_sub_isUpperRegular (hr'.trans_le le_top).ne
    have hlam_le : lam ≤ θ := fun y ↦
      tsub_le_iff_right.mpr ((le_of_lt hr').trans (isSaturated_iff_le_add.mp hθ y x))
    have hr'x : r' = lam x := by simp only [lam, δ.appDist_singleton x, tsub_zero]
    exact hrr'.trans_le (hr'x.trans_le (le_saturation_of_isUpperRegular hlam_ur hlam_le x))
  · intro heq; rw [← heq]; exact isSaturated_saturation δ θ

/-- For every upper regular function $\lambda$,
$\rho_X(\theta, \lambda) = \rho_X(\uparrow\theta, \lambda)$. -/
theorem rhoDist_saturation_eq {δ : ApproachSpace X} (θ : X → ℝ≥0∞) {lam : X → ℝ≥0∞}
    (hlam : IsUpperRegular δ lam) :
    LawvereMetric.rhoDist X θ lam = LawvereMetric.rhoDist X (saturation δ θ) lam := by
  refine le_antisymm ?_ ?_
  · rw [LawvereMetric.rhoDist_le_iff]; intro x
    exact (tsub_le_tsub_left (saturation_le δ θ x) (lam x)).trans
      (LawvereMetric.sub_le_rhoDist (saturation δ θ) lam x)
  · rw [LawvereMetric.rhoDist_le_iff_le_add]; intro x
    let r : ℝ≥0∞ := LawvereMetric.rhoDist X θ lam
    have hsub_le : (fun y ↦ lam y - r) ≤ θ := fun y ↦
      tsub_le_iff_right.mpr ((LawvereMetric.le_rhoDist_add θ lam y).trans_eq (add_comm _ _))
    exact tsub_le_iff_left.mp (le_saturation_of_isUpperRegular (hlam.sub_const r) hsub_le x)

/-- Pointwise formula
$\uparrow\theta(x) = \sup_{\lambda \in \mathfrak{U}X} (\lambda(x) - \rho_X(\theta, \lambda))$. -/
theorem saturation_apply_eq_iSup_sub_rhoDist (δ : ApproachSpace X) (θ : X → ℝ≥0∞) (x : X) :
    saturation δ θ x =
      ⨆ lam : { lam : X → ℝ≥0∞ // IsUpperRegular δ lam },
        lam.1 x - LawvereMetric.rhoDist X θ lam.1 := by
  refine le_antisymm (iSup_le fun lam ↦ ?_) (iSup_le fun lam ↦ ?_)
  · have h0 : LawvereMetric.rhoDist X θ lam.1 = 0 :=
      (LawvereMetric.rhoDist_eq_zero_iff X).mpr lam.2.2
    refine le_iSup_of_le ⟨lam.1, lam.2.1⟩ ?_; rw [h0, tsub_zero]
  · let r : ℝ≥0∞ := LawvereMetric.rhoDist X θ lam.1
    have hsub_le : (fun y ↦ lam.1 y - r) ≤ θ := fun y ↦
      tsub_le_iff_right.mpr ((LawvereMetric.le_rhoDist_add θ lam.1 y).trans_eq (add_comm _ _))
    exact le_saturation_of_isUpperRegular (lam.2.sub_const r) hsub_le x

/-- Function-level representation of `ApproachSpace.saturation` via upper regular functions. -/
theorem saturation_eq_iSup_sub_rhoDist (δ : ApproachSpace X) (θ : X → ℝ≥0∞) :
    saturation δ θ =
      fun x ↦ ⨆ lam : { lam : X → ℝ≥0∞ // IsUpperRegular δ lam },
        lam.1 x - LawvereMetric.rhoDist X θ lam.1 :=
  funext (saturation_apply_eq_iSup_sub_rhoDist δ θ)

end SpecializationAndSaturation

section Witnesses

/-- On `ApproachSpace.sierpinski`, `id` is lower regular. -/
theorem isLowerRegular_id_sierpinski : IsLowerRegular sierpinski (id : ℝ≥0∞ → ℝ≥0∞) :=
  IsContraction.id

/-- Bundled lower regular identity function on `ApproachSpace.sierpinski`. -/
def sierpinskiIdLowerRegular : @LowerRegular ℝ≥0∞ sierpinski :=
  @LowerRegular.mk ℝ≥0∞ sierpinski id isLowerRegular_id_sierpinski

/-- Concrete non-degeneracy of `@LowerRegular ℝ≥0∞ sierpinski`. -/
theorem sierpinskiIdLowerRegular_nontrivial :
    sierpinskiIdLowerRegular ≠ (@LowerRegular.instCompleteLattice ℝ≥0∞ sierpinski).bot ∧
      sierpinskiIdLowerRegular ≠ (@LowerRegular.instCompleteLattice ℝ≥0∞ sierpinski).top ∧
      (@LowerRegular.toFun ℝ≥0∞ sierpinski sierpinskiIdLowerRegular) 1 = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, rfl⟩
  · have h1 := congrArg (fun f : @LowerRegular ℝ≥0∞ sierpinski ↦
      @LowerRegular.toFun ℝ≥0∞ sierpinski f 1) h
    change (1 : ℝ≥0∞) = 0 at h1; norm_num at h1
  · have h0 := congrArg (fun f : @LowerRegular ℝ≥0∞ sierpinski ↦
      @LowerRegular.toFun ℝ≥0∞ sierpinski f 0) h
    change (0 : ℝ≥0∞) = ⊤ at h0; simp at h0

/-- Negative lower-regularity witness on `ApproachSpace.sierpinski`. -/
theorem not_isLowerRegular_two_mul_sierpinski :
    ¬ IsLowerRegular sierpinski (fun x : ℝ≥0∞ ↦ 2 * x) := not_isContraction_sierpinski_example

/-- Positive upper-regularity witness on `ApproachSpace.sierpinski`. -/
theorem isUpperRegular_one_sub_sierpinski :
    IsUpperRegular sierpinski (fun x : ℝ≥0∞ ↦ 1 - x) :=
  isLowerRegular_id_sierpinski.const_sub_isUpperRegular ENNReal.one_ne_top

/-- Bundled upper regular function `x ↦ 1 - x` on `ApproachSpace.sierpinski`. -/
def sierpinskiOneSubUpperRegular : @UpperRegular ℝ≥0∞ sierpinski :=
  @UpperRegular.mk ℝ≥0∞ sierpinski (fun x ↦ 1 - x) isUpperRegular_one_sub_sierpinski

/-- Unsaturated witness on `ApproachSpace.sierpinski`: `x ↦ min x 1` is neither upper regular
nor saturated, and satisfies `saturation θ ≠ θ`. -/
theorem not_isSaturated_min_one_sierpinski :
    ¬ IsSaturated sierpinski (fun x : ℝ≥0∞ ↦ min x 1) ∧
      ¬ IsUpperRegular sierpinski (fun x : ℝ≥0∞ ↦ min x 1) ∧
      saturation sierpinski (fun x : ℝ≥0∞ ↦ min x 1) ≠ (fun x : ℝ≥0∞ ↦ min x 1) := by
  have hnsat : ¬ IsSaturated sierpinski (fun x : ℝ≥0∞ ↦ min x 1) := by
    intro h; have h01 := isSaturated_iff_le_add.mp h 0 1
    rw [sierpinski_appDist_singleton] at h01; norm_num at h01
  refine ⟨hnsat, fun hur ↦ hnsat hur.isCoweight_specMetric, fun hsat ↦
    hnsat (isSaturated_iff_saturation_eq.mpr hsat)⟩

/-- Indicator of `(0, ∞)` on `ℝ`, valued in `[0, ∞]`. -/
noncomputable def omegaRealIndicatorLower : ℝ → ℝ≥0∞ := by
  classical exact fun x ↦ if x ≤ 0 then 0 else 1

/-- Positive lower-regularity witness on `ApproachSpace.omega ℝ`. -/
theorem isLowerRegular_omegaRealIndicatorLower :
    IsLowerRegular (omega ℝ) omegaRealIndicatorLower := by
  classical
  rw [isLowerRegular_iff_le_add]; intro x A _
  by_cases hxA : x ∈ closure A
  · rw [omega_appDist_of_mem hxA, zero_add]
    by_cases hx : x ≤ 0
    · simp only [omegaRealIndicatorLower, hx, ↓reduceIte, zero_le]
    · obtain ⟨a, ha_pos, haA⟩ := mem_closure_iff.mp hxA (Set.Ioi 0) isOpen_Ioi (lt_of_not_ge hx)
      have h1 : (1 : ℝ≥0∞) ≤ omegaRealIndicatorLower a := by
        simp only [omegaRealIndicatorLower, not_le_of_gt ha_pos, ↓reduceIte, le_refl]
      rw [show omegaRealIndicatorLower x = 1 by simp only [omegaRealIndicatorLower, hx, ↓reduceIte]]
      exact h1.trans (le_sSup (Set.mem_image_of_mem omegaRealIndicatorLower haA))
  · rw [omega_appDist_of_notMem hxA, top_add]; exact le_top

/-- Bundled lower regular function on `ApproachSpace.omega ℝ`. -/
noncomputable def omegaRealLowerRegular : @LowerRegular ℝ (omega ℝ) :=
  @LowerRegular.mk ℝ (omega ℝ) omegaRealIndicatorLower isLowerRegular_omegaRealIndicatorLower

/-- Positive upper-regularity witness on `ApproachSpace.omega ℝ`. -/
theorem isUpperRegular_omegaRealIndicatorUpper :
    IsUpperRegular (omega ℝ) (fun x : ℝ ↦ 1 - omegaRealIndicatorLower x) :=
  isLowerRegular_omegaRealIndicatorLower.const_sub_isUpperRegular ENNReal.one_ne_top

/-- Bundled upper regular function on `ApproachSpace.omega ℝ`. -/
noncomputable def omegaRealUpperRegular : @UpperRegular ℝ (omega ℝ) :=
  @UpperRegular.mk ℝ (omega ℝ) (fun x : ℝ ↦ 1 - omegaRealIndicatorLower x)
    isUpperRegular_omegaRealIndicatorUpper

/-- Negative lower-regularity witness on `ApproachSpace.omega ℝ`. -/
theorem not_isLowerRegular_omegaRealIndicatorUpper :
    ¬ IsLowerRegular (omega ℝ) (fun x : ℝ ↦ 1 - omegaRealIndicatorLower x) := by
  classical
  intro h
  have hle := h.le_add_sSup 0 (⟨1, by simp⟩ : (Set.Ioi (0 : ℝ)).Nonempty)
  rw [omega_appDist_real_Ioi, zero_add] at hle
  have hs : sSup ((fun x : ℝ ↦ 1 - omegaRealIndicatorLower x) '' Set.Ioi 0) = 0 := by
    rw [← nonpos_iff_eq_zero]; exact sSup_le (by
      rintro _ ⟨a, ha, rfl⟩; simp [omegaRealIndicatorLower, not_le_of_gt ha])
  rw [hs, show 1 - omegaRealIndicatorLower 0 = 1 by simp [omegaRealIndicatorLower]] at hle
  norm_num at hle

/-- Separation witness on `ApproachSpace.omega ℝ`: `omegaRealIndicatorLower` is saturated in
`omega ℝ`, yet is not upper regular. -/
theorem isSaturated_omegaRealIndicatorLower_not_isUpperRegular :
    IsSaturated (omega ℝ) omegaRealIndicatorLower ∧
      saturation (omega ℝ) omegaRealIndicatorLower = omegaRealIndicatorLower ∧
      ¬ IsUpperRegular (omega ℝ) omegaRealIndicatorLower := by
  have hsat : IsSaturated (omega ℝ) omegaRealIndicatorLower := by
    rw [isSaturated_iff_le_add]; intro x y; by_cases hxy : x = y
    · subst hxy; exact le_self_add
    · have hnot : x ∉ closure ({y} : Set ℝ) := by rw [isClosed_singleton.closure_eq]; exact hxy
      rw [omega_appDist_of_notMem hnot, add_top]; exact le_top
  refine ⟨hsat, isSaturated_iff_saturation_eq.mp hsat, fun hur ↦ ?_⟩
  exact not_isLowerRegular_omegaRealIndicatorUpper (hur.const_sub_isLowerRegular 1)

/-- Concrete non-degeneracy of `@UpperRegular ℝ≥0∞ sierpinski`. -/
theorem sierpinskiOneSubUpperRegular_nontrivial :
    sierpinskiOneSubUpperRegular ≠ (@UpperRegular.instCompleteLattice ℝ≥0∞ sierpinski).bot ∧
      sierpinskiOneSubUpperRegular ≠ (@UpperRegular.instCompleteLattice ℝ≥0∞ sierpinski).top ∧
      (@UpperRegular.toFun ℝ≥0∞ sierpinski sierpinskiOneSubUpperRegular) 0 = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, by simp [sierpinskiOneSubUpperRegular]⟩
  · have h0 := congrArg (fun f : @UpperRegular ℝ≥0∞ sierpinski ↦
      @UpperRegular.toFun ℝ≥0∞ sierpinski f 0) h
    change (1 : ℝ≥0∞) - 0 = 0 at h0; simp at h0
  · have h1 := congrArg (fun f : @UpperRegular ℝ≥0∞ sierpinski ↦
      @UpperRegular.toFun ℝ≥0∞ sierpinski f 1) h
    change (1 : ℝ≥0∞) - 1 = ⊤ at h1; simp at h1

/-- Concrete non-degeneracy of `@LowerRegular ℝ (omega ℝ)` and `@UpperRegular ℝ (omega ℝ)`. -/
theorem omegaRealRegular_nontrivial :
    omegaRealLowerRegular ≠ (@LowerRegular.instCompleteLattice ℝ (omega ℝ)).bot ∧
      omegaRealLowerRegular ≠ (@LowerRegular.instCompleteLattice ℝ (omega ℝ)).top ∧
      omegaRealUpperRegular ≠ (@UpperRegular.instCompleteLattice ℝ (omega ℝ)).bot ∧
      omegaRealUpperRegular ≠ (@UpperRegular.instCompleteLattice ℝ (omega ℝ)).top := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun f : @LowerRegular ℝ (omega ℝ) ↦
      @LowerRegular.toFun ℝ (omega ℝ) f 1) h
    change omegaRealIndicatorLower 1 = 0 at h1
    simp [omegaRealIndicatorLower] at h1
  · have h0 := congrArg (fun f : @LowerRegular ℝ (omega ℝ) ↦
      @LowerRegular.toFun ℝ (omega ℝ) f 0) h
    change omegaRealIndicatorLower 0 = ⊤ at h0
    simp [omegaRealIndicatorLower] at h0
  · have h0 := congrArg (fun f : @UpperRegular ℝ (omega ℝ) ↦
      @UpperRegular.toFun ℝ (omega ℝ) f 0) h
    change 1 - omegaRealIndicatorLower 0 = 0 at h0
    simp [omegaRealIndicatorLower] at h0
  · have h1 := congrArg (fun f : @UpperRegular ℝ (omega ℝ) ↦
      @UpperRegular.toFun ℝ (omega ℝ) f 1) h
    change 1 - omegaRealIndicatorLower 1 = ⊤ at h1
    simp [omegaRealIndicatorLower] at h1

end Witnesses

end Topology.ApproachSpace
