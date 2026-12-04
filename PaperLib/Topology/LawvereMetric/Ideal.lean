module

public import PaperLib.Topology.LawvereMetric.Defs
public import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Forward Cauchy Nets, `[0, ∞]`-Ideals, and `[0, ∞]`-Filters in Lawvere Metric Spaces

This module develops forward and backward Cauchy nets, net weight limits, `[0, ∞]`-ideals,
irreducible weights, flat weights, and `[0, ∞]`-filters on Lawvere metric spaces, establishing the
three-way equivalence between `[0, ∞]`-ideals, inhabited irreducible weights, and inhabited flat
weights, together with its dual for `[0, ∞]`-filters, order-ideal weights, and pushforward
preservation along non-expansive maps.

## Main declarations

* **Forward Cauchy nets and net weight limits**: `LawvereMetric.IsForwardCauchy`,
  `LawvereMetric.isForwardCauchy_iff_forall_pos`,
  `LawvereMetric.isForwardCauchy_iff_forall_pos_lt`, `LawvereMetric.netWeightLimit`,
  `LawvereMetric.isWeight_netWeightLimit`,
  `LawvereMetric.isInhabitedWeight_netWeightLimit_of_isForwardCauchy`,
  `LawvereMetric.fork_netWeightLimit_coweight`.
* **`[0, ∞]`-ideals, irreducibility, and flatness**: `LawvereMetric.IsWeightIdeal`,
  `LawvereMetric.IsIrreducibleWeight`, `LawvereMetric.IsFlatWeight`,
  `LawvereMetric.exists_small_and_near_of_isIrreducibleWeight`,
  `LawvereMetric.isWeightIdeal_of_isForwardCauchy`, `LawvereMetric.isWeightIdeal_tfae`.
* **Backward Cauchy nets and `[0, ∞]`-filters**: `LawvereMetric.IsBackwardCauchy`,
  `LawvereMetric.netCoweightLimit`, `LawvereMetric.IsWeightFilter`,
  `LawvereMetric.IsIrreducibleCoweight`, `LawvereMetric.IsFlatCoweight`,
  `LawvereMetric.isWeightFilter_of_isBackwardCauchy`, `LawvereMetric.isWeightFilter_tfae`.
* **Ideal and filter calculus**: `LawvereMetric.isWeightIdeal_yonedaMap`,
  `LawvereMetric.isWeightFilter_dist_left`, `LawvereMetric.idealWeight`,
  `LawvereMetric.isWeightIdeal_idealWeight`, `LawvereMetric.fork_pushWeight_coweight`,
  `LawvereMetric.IsWeightIdeal.pushWeight`.
* **Non-vacuity and separation witnesses**: `LawvereMetric.isWeightIdeal_const_zero_natLe`,
  `LawvereMetric.not_isIrreducibleWeight_const_zero_boolDiscrete`.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace LawvereMetric

private lemma ennreal_le_of_forall_pos_le_add {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ b + (ε : ℝ≥0∞)) : a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  simpa only [add_comm] using h ε hε

private lemma ennreal_eq_zero_of_forall_pos_le {a : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ (ε : ℝ≥0∞)) : a = 0 :=
  nonpos_iff_eq_zero.mp (ennreal_le_of_forall_pos_le_add fun ε hε ↦ by
    simpa only [zero_add] using h ε hε)

private lemma iSup_max_eq {ι : Sort*} (f g : ι → ℝ≥0∞) :
    ⨆ i : ι, max (f i) (g i) = max (⨆ i : ι, f i) (⨆ i : ι, g i) :=
  le_antisymm
    (iSup_le fun i ↦ max_le ((le_iSup f i).trans (le_max_left _ _))
      ((le_iSup g i).trans (le_max_right _ _)))
    (max_le
      (iSup_le fun i ↦ (le_max_left (f i) (g i)).trans (le_iSup (fun j ↦ max (f j) (g j)) i))
      (iSup_le fun i ↦ (le_max_right (f i) (g i)).trans (le_iSup (fun j ↦ max (f j) (g j)) i)))

private lemma iInf_max_eq_of_antitone {I : Type*} [Preorder I] [IsDirectedOrder I]
    {F G : I → ℝ≥0∞} (hF : Antitone F) (hG : Antitone G) :
    ⨅ i : I, max (F i) (G i) = max (⨅ i : I, F i) (⨅ i : I, G i) := by
  refine le_antisymm ?_ (max_le
    (le_iInf fun i ↦ (iInf_le F i).trans (le_max_left _ _))
    (le_iInf fun i ↦ (iInf_le G i).trans (le_max_right _ _)))
  refine le_of_forall_gt fun a ha ↦ ?_
  have hFa : ⨅ i : I, F i < a := (le_max_left _ _).trans_lt ha
  have hGa : ⨅ i : I, G i < a := (le_max_right _ _).trans_lt ha
  obtain ⟨i₁, hi₁⟩ := iInf_lt_iff.mp hFa
  obtain ⟨i₂, hi₂⟩ := iInf_lt_iff.mp hGa
  obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge i₁ i₂
  exact (iInf_le (fun i ↦ max (F i) (G i)) k).trans_lt
    (max_lt ((hF hk₁).trans_lt hi₁) ((hG hk₂).trans_lt hi₂))

private lemma tfae_of_three {P Q R : Prop} (hPQ : P → Q) (hQR : Q → R) (hRP : R → P) :
    List.TFAE [P, Q, R] := by
  refine List.tfae_of_forall (b := P) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact Iff.rfl
  · exact ⟨fun h ↦ hRP (hQR h), hPQ⟩
  · exact ⟨hRP, fun h ↦ hQR (hPQ h)⟩

/-! ### 1. Forward Cauchy Nets and Net Weight Limits -/

section ForwardCauchyAndLimits

variable {X I : Type*}

/-- A net `x : I → X` indexed by a preorder `I` is *forward Cauchy* in `(X, d)` if `I` is
nonempty and directed and `⨅ i, ⨆ (j ≥ i) (k ≥ j), d (x j) (x k) = 0`. -/
def IsForwardCauchy [Preorder I] (d : X → X → ℝ≥0∞) (x : I → X) : Prop :=
  IsDirectedOrder I ∧ Nonempty I ∧ ⨅ i : I, ⨆ (j : I) (_ : i ≤ j) (k : I) (_ : j ≤ k),
    d (x j) (x k) = 0

/-- Definitional equation for `IsForwardCauchy`. -/
lemma isForwardCauchy_def [Preorder I] (d : X → X → ℝ≥0∞) (x : I → X) :
    IsForwardCauchy d x = (IsDirectedOrder I ∧ Nonempty I ∧
      ⨅ i : I, ⨆ (j : I) (_ : i ≤ j) (k : I) (_ : j ≤ k), d (x j) (x k) = 0) := rfl

/-- Unpacked characterization of `IsForwardCauchy`. -/
@[simp, grind =]
lemma isForwardCauchy_iff [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X} :
    IsForwardCauchy d x ↔ IsDirectedOrder I ∧ Nonempty I ∧
      ⨅ i : I, ⨆ (j : I) (_ : i ≤ j) (k : I) (_ : j ≤ k), d (x j) (x k) = 0 := Iff.rfl

lemma IsForwardCauchy.isDirectedOrder [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X}
    (hx : IsForwardCauchy d x) : IsDirectedOrder I := hx.1

lemma IsForwardCauchy.nonempty [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X}
    (hx : IsForwardCauchy d x) : Nonempty I := hx.2.1

/-- Strict-inequality `ε`-characterization of forward Cauchy nets. -/
theorem isForwardCauchy_iff_forall_pos_lt [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X} :
    IsForwardCauchy d x ↔ IsDirectedOrder I ∧ Nonempty I ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ i : I, ∀ j k : I, i ≤ j → j ≤ k → d (x j) (x k) < (ε : ℝ≥0∞) := by
  refine ⟨fun ⟨hdir, hne, hinf⟩ ↦ ⟨hdir, hne, fun ε hε ↦ ?_⟩,
    fun ⟨hdir, hne, hfor⟩ ↦ ⟨hdir, hne, ennreal_eq_zero_of_forall_pos_le fun ε hε ↦ ?_⟩⟩
  · have hlt : ⨅ i : I, ⨆ (j : I) (_ : i ≤ j) (k : I) (_ : j ≤ k), d (x j) (x k) <
        (ε : ℝ≥0∞) := by
      rw [hinf]; exact ENNReal.coe_pos.mpr hε
    obtain ⟨i, hi⟩ := iInf_lt_iff.mp hlt
    refine ⟨i, fun j k hij hjk ↦ ?_⟩
    have h1 : d (x j) (x k) ≤ ⨆ (k' : I) (_ : j ≤ k'), d (x j) (x k') :=
      (le_iSup (fun _ : j ≤ k ↦ d (x j) (x k)) hjk).trans
        (le_iSup (fun k' : I ↦ ⨆ (_ : j ≤ k'), d (x j) (x k')) k)
    have h2 : (⨆ (k' : I) (_ : j ≤ k'), d (x j) (x k')) ≤
        ⨆ (j' : I) (_ : i ≤ j') (k' : I) (_ : j' ≤ k'), d (x j') (x k') :=
      (le_iSup (fun _ : i ≤ j ↦ ⨆ (k' : I) (_ : j ≤ k'), d (x j) (x k')) hij).trans
        (le_iSup (fun j' : I ↦ ⨆ (_ : i ≤ j') (k' : I) (_ : j' ≤ k'), d (x j') (x k')) j)
    exact (h1.trans h2).trans_lt hi
  · obtain ⟨i, hi⟩ := hfor ε hε
    exact (iInf_le (fun i' ↦ ⨆ (j : I) (_ : i' ≤ j) (k : I) (_ : j ≤ k), d (x j) (x k)) i).trans
      (iSup₂_le fun j hij ↦ iSup₂_le fun k hjk ↦ (hi j k hij hjk).le)

/-- Non-strict `ε`-characterization of forward Cauchy nets. -/
theorem isForwardCauchy_iff_forall_pos [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X} :
    IsForwardCauchy d x ↔ IsDirectedOrder I ∧ Nonempty I ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ i : I, ∀ j k : I, i ≤ j → j ≤ k → d (x j) (x k) ≤ (ε : ℝ≥0∞) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hdir, hne, hfor⟩ ↦ ⟨hdir, hne, ennreal_eq_zero_of_forall_pos_le
    fun ε hε ↦ ?_⟩⟩
  · obtain ⟨hdir, hne, hlt⟩ := isForwardCauchy_iff_forall_pos_lt.mp hx
    exact ⟨hdir, hne, fun ε hε ↦
      let ⟨i, hi⟩ := hlt ε hε
      ⟨i, fun j k hij hjk ↦ (hi j k hij hjk).le⟩⟩
  · obtain ⟨i, hi⟩ := hfor ε hε
    exact (iInf_le (fun i' ↦ ⨆ (j : I) (_ : i' ≤ j) (k : I) (_ : j ≤ k), d (x j) (x k)) i).trans
      (iSup₂_le fun j hij ↦ iSup₂_le fun k hjk ↦ hi j k hij hjk)

/-- Forward Cauchy tail witness with bound `≤ ε`. -/
lemma IsForwardCauchy.exists_le [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X}
    (hx : IsForwardCauchy d x) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ i : I, ∀ j k : I, i ≤ j → j ≤ k → d (x j) (x k) ≤ (ε : ℝ≥0∞) :=
  (isForwardCauchy_iff_forall_pos.mp hx).2.2 ε hε

/-- Forward Cauchy tail witness with strict bound `< ε`. -/
lemma IsForwardCauchy.exists_lt [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X}
    (hx : IsForwardCauchy d x) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ i : I, ∀ j k : I, i ≤ j → j ≤ k → d (x j) (x k) < (ε : ℝ≥0∞) :=
  (isForwardCauchy_iff_forall_pos_lt.mp hx).2.2 ε hε

/-- Non-expansive maps preserve forward Cauchy nets. -/
theorem IsNonExpansive.isForwardCauchy [Preorder I] {Y : Type*} {dX : X → X → ℝ≥0∞}
    {dY : Y → Y → ℝ≥0∞} {f : X → Y} (hf : IsNonExpansive dX dY f) {x : I → X}
    (hx : IsForwardCauchy dX x) : IsForwardCauchy dY (f ∘ x) := by
  rw [isForwardCauchy_iff_forall_pos]
  refine ⟨hx.isDirectedOrder, hx.nonempty, fun ε hε ↦ ?_⟩
  obtain ⟨i, hi⟩ := hx.exists_le hε
  exact ⟨i, fun j k hij hjk ↦ (hf (x j) (x k)).trans (hi j k hij hjk)⟩

/-- Constant nets on nonempty directed preorders in a Lawvere metric space are forward Cauchy. -/
theorem isForwardCauchy_const [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (a : X) :
    IsForwardCauchy d (fun _ : I ↦ a) := by
  refine ⟨inferInstance, inferInstance, nonpos_iff_eq_zero.mp ?_⟩
  refine (iInf_le _ (Classical.arbitrary I)).trans
    (iSup₂_le fun _ _ ↦ iSup₂_le fun _ _ ↦ (hd.self a).le)

/-- The *net weight limit* associated with a net `x : I → X` is
`netWeightLimit d x y = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d y (x j)`. -/
noncomputable def netWeightLimit [LE I] (d : X → X → ℝ≥0∞) (x : I → X) (y : X) : ℝ≥0∞ :=
  ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d y (x j)

/-- Definitional equation for `netWeightLimit`. -/
lemma netWeightLimit_def [LE I] (d : X → X → ℝ≥0∞) (x : I → X) (y : X) :
    netWeightLimit d x y = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d y (x j) := rfl

/-- The net weight limit of any net in a Lawvere metric space is a weight. -/
theorem isWeight_netWeightLimit [LE I] {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : I → X) :
    IsWeight d (netWeightLimit d x) := by
  have h : IsWeight d (fun y ↦ ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d y (x j)) :=
    isWeight_iInf_apply fun i ↦ isWeight_iSup_apply fun j ↦
      isWeight_iSup_apply fun _ ↦ isWeight_dist_right hd (x j)
  exact fun y₁ y₂ ↦ h.le_add y₁ y₂

/-- The net weight limit of any forward Cauchy net is an inhabited weight. -/
theorem isInhabitedWeight_netWeightLimit_of_isForwardCauchy [Preorder I] {d : X → X → ℝ≥0∞}
    {x : I → X} (hx : IsForwardCauchy d x) :
    IsInhabitedWeight (netWeightLimit d x) := by
  rw [isInhabitedWeight_iff_iInf_eq_zero]
  refine ennreal_eq_zero_of_forall_pos_le fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := hx.exists_le hε
  refine (iInf_le (fun y ↦ netWeightLimit d x y) (x i)).trans ?_
  refine (iInf_le (fun i' ↦ ⨆ (j : I) (_ : i' ≤ j), d (x i) (x j)) i).trans ?_
  exact iSup₂_le fun j hij ↦ hi i j le_rfl hij

/-- Pairing the net weight limit of a forward Cauchy net with a coweight `lam` equals the
asymptotic supremum `⨅ i, ⨆ (j ≥ i), lam (x j)`. -/
theorem fork_netWeightLimit_coweight [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X}
    (hx : IsForwardCauchy d x) {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam) :
    fork (netWeightLimit d x) lam = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), lam (x j) := by
  refine le_antisymm ?_ ?_
  · refine ennreal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hx.exists_le hε
    rw [add_comm, ENNReal.add_iInf]
    refine le_iInf fun i ↦ ?_
    have : IsDirectedOrder I := hx.isDirectedOrder
    obtain ⟨i₁, hi₀₁, hii₁⟩ := exists_ge_ge i₀ i
    refine (fork_le_add (netWeightLimit d x) lam (x i₁)).trans (add_le_add ?_ ?_)
    · refine (iInf_le (fun i' ↦ ⨆ (j : I) (_ : i' ≤ j), d (x i₁) (x j)) i₁).trans ?_
      exact iSup₂_le fun j hij ↦ hi₀ i₁ j hi₀₁ hij
    · exact le_iSup₂_of_le i₁ hii₁ le_rfl
  · refine le_fork_iff.mpr fun y ↦ ?_
    rw [netWeightLimit_def, ENNReal.iInf_add]
    refine le_iInf fun i ↦ (iInf_le (fun i' ↦ ⨆ (j : I) (_ : i' ≤ j), lam (x j)) i).trans ?_
    rw [ENNReal.biSup_add' ⟨i, le_rfl⟩]
    exact iSup₂_le fun j hij ↦
      le_iSup₂_of_le j hij ((hlam y (x j)).trans_eq (add_comm _ _))

end ForwardCauchyAndLimits

/-! ### 2. `[0, ∞]`-Ideals, Irreducibility, Flatness, and the Three-Way Equivalence -/

section IdealsAndCharacterizations

universe u v

/-- A weight `φ : X → ℝ≥0∞` is a *`[0, ∞]`-ideal* of `(X, d)` if it is the net weight limit of
some forward Cauchy net indexed by a nonempty directed preorder in the same universe as `X`. -/
def IsWeightIdeal {X : Type u} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) : Prop :=
  IsWeight d φ ∧ ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
    (x : I → X), IsForwardCauchy d x ∧ φ = netWeightLimit d x

/-- Definitional equation for `IsWeightIdeal`. -/
lemma isWeightIdeal_def {X : Type u} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) :
    IsWeightIdeal d φ = (IsWeight d φ ∧ ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I)
      (_ : Nonempty I) (x : I → X), IsForwardCauchy d x ∧ φ = netWeightLimit d x) := rfl

/-- Unpacked characterization of `IsWeightIdeal`. -/
lemma isWeightIdeal_iff {X : Type u} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} :
    IsWeightIdeal d φ ↔ IsWeight d φ ∧ ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I)
      (_ : Nonempty I) (x : I → X), IsForwardCauchy d x ∧ φ = netWeightLimit d x := Iff.rfl

lemma IsWeightIdeal.isWeight {X : Type u} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞}
    (hφ : IsWeightIdeal d φ) : IsWeight d φ := hφ.1

lemma IsWeightIdeal.isInhabitedWeight {X : Type u} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞}
    (hφ : IsWeightIdeal d φ) : IsInhabitedWeight φ := by
  obtain ⟨_, _, _, _, _, x, hx, rfl⟩ := hφ
  exact isInhabitedWeight_netWeightLimit_of_isForwardCauchy hx

/-- A weight `φ` of `(X, d)` is *irreducible* if whenever `min (φ₁ x) (φ₂ x) ≤ φ x` for all `x`
with `φ₁, φ₂` weights, either `∀ x, φ₁ x ≤ φ x` or `∀ x, φ₂ x ≤ φ x`. -/
def IsIrreducibleWeight {X : Type*} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) : Prop :=
  IsWeight d φ ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsWeight d φ₁ → IsWeight d φ₂ →
    (∀ x, min (φ₁ x) (φ₂ x) ≤ φ x) → (∀ x, φ₁ x ≤ φ x) ∨ (∀ x, φ₂ x ≤ φ x)

/-- Definitional equation for `IsIrreducibleWeight`. -/
lemma isIrreducibleWeight_def {X : Type*} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) :
    IsIrreducibleWeight d φ = (IsWeight d φ ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsWeight d φ₁ → IsWeight d φ₂ →
      (∀ x, min (φ₁ x) (φ₂ x) ≤ φ x) → (∀ x, φ₁ x ≤ φ x) ∨ (∀ x, φ₂ x ≤ φ x)) := rfl

/-- Unpacked characterization of `IsIrreducibleWeight`. -/
lemma isIrreducibleWeight_iff {X : Type*} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} :
    IsIrreducibleWeight d φ ↔ IsWeight d φ ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsWeight d φ₁ → IsWeight d φ₂ →
      (∀ x, min (φ₁ x) (φ₂ x) ≤ φ x) → (∀ x, φ₁ x ≤ φ x) ∨ (∀ x, φ₂ x ≤ φ x) := Iff.rfl

lemma IsIrreducibleWeight.isWeight {X : Type*} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞}
    (hφ : IsIrreducibleWeight d φ) : IsWeight d φ := hφ.1

/-- A weight `φ` of `(X, d)` is *flat* if `fork φ (fun x ↦ max (lam₁ x) (lam₂ x)) =
max (fork φ lam₁) (fork φ lam₂)` for all coweights `lam₁, lam₂`. -/
def IsFlatWeight {X : Type*} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) : Prop :=
  IsWeight d φ ∧ ∀ lam₁ lam₂ : X → ℝ≥0∞, IsCoweight d lam₁ → IsCoweight d lam₂ →
    fork φ (fun x ↦ max (lam₁ x) (lam₂ x)) = max (fork φ lam₁) (fork φ lam₂)

/-- Definitional equation for `IsFlatWeight`. -/
lemma isFlatWeight_def {X : Type*} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) :
    IsFlatWeight d φ = (IsWeight d φ ∧ ∀ lam₁ lam₂ : X → ℝ≥0∞, IsCoweight d lam₁ →
      IsCoweight d lam₂ → fork φ (fun x ↦ max (lam₁ x) (lam₂ x)) =
        max (fork φ lam₁) (fork φ lam₂)) := rfl

/-- Unpacked characterization of `IsFlatWeight`. -/
lemma isFlatWeight_iff {X : Type*} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} :
    IsFlatWeight d φ ↔ IsWeight d φ ∧ ∀ lam₁ lam₂ : X → ℝ≥0∞, IsCoweight d lam₁ →
      IsCoweight d lam₂ → fork φ (fun x ↦ max (lam₁ x) (lam₂ x)) =
        max (fork φ lam₁) (fork φ lam₂) := Iff.rfl

lemma IsFlatWeight.isWeight {X : Type*} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞}
    (hφ : IsFlatWeight d φ) : IsWeight d φ := hφ.1

lemma IsFlatWeight.fork_max {X : Type*} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞}
    (hφ : IsFlatWeight d φ) {lam₁ lam₂ : X → ℝ≥0∞}
    (h₁ : IsCoweight d lam₁) (h₂ : IsCoweight d lam₂) :
    fork φ (fun x ↦ max (lam₁ x) (lam₂ x)) = max (fork φ lam₁) (fork φ lam₂) :=
  hφ.2 lam₁ lam₂ h₁ h₂

/-- The net weight limit of any forward Cauchy net in a Lawvere metric space (over any index
universe `Type v`) is a flat weight. -/
theorem isFlatWeight_netWeightLimit_of_isForwardCauchy {X : Type u} {I : Type v} [Preorder I]
    {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {x : I → X} (hx : IsForwardCauchy d x) :
    IsFlatWeight d (netWeightLimit d x) := by
  refine ⟨isWeight_netWeightLimit hd x, fun lam₁ lam₂ h₁ h₂ ↦ ?_⟩
  rw [fork_netWeightLimit_coweight hx (h₁.max h₂),
    fork_netWeightLimit_coweight hx h₁,
    fork_netWeightLimit_coweight hx h₂]
  have : IsDirectedOrder I := hx.isDirectedOrder
  have hmax : (⨅ i : I, ⨆ (j : I) (_ : i ≤ j), max (lam₁ (x j)) (lam₂ (x j))) =
      ⨅ i : I, max (⨆ (j : I) (_ : i ≤ j), lam₁ (x j))
        (⨆ (j : I) (_ : i ≤ j), lam₂ (x j)) := by
    refine iInf_congr fun i ↦ ?_
    calc
      ⨆ (j : I) (_ : i ≤ j), max (lam₁ (x j)) (lam₂ (x j))
        = ⨆ j : I, max (⨆ (_ : i ≤ j), lam₁ (x j)) (⨆ (_ : i ≤ j), lam₂ (x j)) := by
          refine iSup_congr fun j ↦ ?_
          by_cases hij : i ≤ j <;> simp [hij]
      _ = max (⨆ (j : I) (_ : i ≤ j), lam₁ (x j)) (⨆ (j : I) (_ : i ≤ j), lam₂ (x j)) :=
          iSup_max_eq _ _
  rw [hmax]
  refine iInf_max_eq_of_antitone (fun i₁ i₂ h ↦ ?_) (fun i₁ i₂ h ↦ ?_)
  · exact iSup₂_le fun j hij ↦ le_iSup₂_of_le j (h.trans hij) le_rfl
  · exact iSup₂_le fun j hij ↦ le_iSup₂_of_le j (h.trans hij) le_rfl

/-- Every flat weight is irreducible. -/
theorem IsFlatWeight.isIrreducibleWeight {X : Type*} {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞}
    (hflat : IsFlatWeight d φ) : IsIrreducibleWeight d φ := by
  refine ⟨hflat.isWeight, fun φ₁ φ₂ h₁ h₂ hmin ↦ ?_⟩
  have htrunc : ∀ b : ℝ≥0,
      (∀ x : X, min (b : ℝ≥0∞) (φ₁ x) ≤ φ x) ∨ (∀ x : X, min (b : ℝ≥0∞) (φ₂ x) ≤ φ x) := by
    intro b
    have hlam1 : IsCoweight d (fun x ↦ (b : ℝ≥0∞) - φ₁ x) := h₁.const_sub_isCoweight b
    have hlam2 : IsCoweight d (fun x ↦ (b : ℝ≥0∞) - φ₂ x) := h₂.const_sub_isCoweight b
    have hmax : (fun x ↦ max ((b : ℝ≥0∞) - φ₁ x) ((b : ℝ≥0∞) - φ₂ x)) =
        fun x ↦ (b : ℝ≥0∞) - min (φ₁ x) (φ₂ x) := funext fun x ↦ by
      rcases le_total (φ₁ x) (φ₂ x) with hle | hle
      · rw [min_eq_left hle, max_eq_left (tsub_le_tsub_left hle _)]
      · rw [min_eq_right hle, max_eq_right (tsub_le_tsub_left hle _)]
    have hb : (b : ℝ≥0∞) ≤ fork φ (fun x ↦ max ((b : ℝ≥0∞) - φ₁ x) ((b : ℝ≥0∞) - φ₂ x)) := by
      rw [hmax, le_fork_iff]
      intro x
      exact le_add_tsub.trans (add_le_add (hmin x) le_rfl)
    rw [hflat.fork_max hlam1 hlam2, le_max_iff] at hb
    have step : ∀ ψ : X → ℝ≥0∞, (b : ℝ≥0∞) ≤ fork φ (fun x ↦ (b : ℝ≥0∞) - ψ x) →
        ∀ x : X, min (b : ℝ≥0∞) (ψ x) ≤ φ x := by
      intro ψ hfork x
      have hx : (b : ℝ≥0∞) ≤ φ x + ((b : ℝ≥0∞) - ψ x) := hfork.trans (fork_le_add _ _ x)
      rcases le_total (b : ℝ≥0∞) (ψ x) with hle | hle
      · rw [min_eq_left hle]
        simpa only [tsub_eq_zero_of_le hle, add_zero] using hx
      · rw [min_eq_right hle]
        have hlt_top : (b : ℝ≥0∞) - ψ x ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top tsub_le_self
        have hsum : ψ x + ((b : ℝ≥0∞) - ψ x) = (b : ℝ≥0∞) := add_tsub_cancel_of_le hle
        exact (ENNReal.add_le_add_iff_right hlt_top).mp (hsum.symm ▸ hx)
    rcases hb with hb₁ | hb₂
    · exact Or.inl (step φ₁ hb₁)
    · exact Or.inr (step φ₂ hb₂)
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hnot
  have hx1_top : φ x₁ < ⊤ := hx₁.trans_le le_top
  have hx2_top : φ x₂ < ⊤ := hx₂.trans_le le_top
  let m : ℝ≥0∞ := max (φ x₁) (φ x₂)
  have hm_top : m < ⊤ := max_lt hx1_top hx2_top
  let b : ℝ≥0 := m.toNNReal + 1
  have hb_add : (m.toNNReal : ℝ≥0∞) < (b : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_one]
    exact ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero
  have hb₁ : φ x₁ < (b : ℝ≥0∞) := by
    have h1 : φ x₁ ≤ (m.toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hm_top.ne]; exact le_max_left _ _
    exact h1.trans_lt hb_add
  have hb₂ : φ x₂ < (b : ℝ≥0∞) := by
    have h2 : φ x₂ ≤ (m.toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hm_top.ne]; exact le_max_right _ _
    exact h2.trans_lt hb_add
  rcases htrunc b with hle₁ | hle₂
  · exact (lt_min hb₁ hx₁).not_ge (hle₁ x₁)
  · exact (lt_min hb₂ hx₂).not_ge (hle₂ x₂)

/-- Key finite-approximation property for inhabited irreducible weights: for every finite set
`F` on which `φ` is finite and every `ε > 0`, there is a point `z` with `φ z < ε` and
`d y z < φ y + ε` for all `y ∈ F`. -/
theorem exists_small_and_near_of_isIrreducibleWeight {X : Type*} {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {φ : X → ℝ≥0∞} (hinh : IsInhabitedWeight φ)
    (hirr : IsIrreducibleWeight d φ) (F : Finset X) (hF : ∀ y ∈ F, φ y < ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ z : X, φ z < (ε : ℝ≥0∞) ∧ ∀ y ∈ F, d y z < φ y + (ε : ℝ≥0∞) := by
  classical
  have haux : ∀ S : Finset X, (∀ y ∈ S, φ y < ⊤) →
      ∃ W : X → ℝ≥0∞, IsWeight d W ∧ (¬ ∀ w, W w ≤ φ w) ∧
        (∀ w, W w ≤ (ε : ℝ≥0∞)) ∧ (∀ y ∈ S, ∀ w, W w ≤ φ y + (ε : ℝ≥0∞) - d y w) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _
      refine ⟨fun _ ↦ (ε : ℝ≥0∞), isWeight_const d _, ?_, fun _ ↦ le_rfl,
        fun _ hy ↦ absurd hy (Finset.notMem_empty _)⟩
      intro hle
      have h0 : ⨅ w : X, φ w = 0 := isInhabitedWeight_iff_iInf_eq_zero.mp hinh
      have hlt : ⨅ w : X, φ w < (ε : ℝ≥0∞) := by rw [h0]; exact ENNReal.coe_pos.mpr hε
      obtain ⟨w, hw⟩ := iInf_lt_iff.mp hlt
      exact hw.not_ge (hle w)
    · intro y S hy ih hS
      obtain ⟨W, hW, hWnot, hWε, hWS⟩ := ih fun u hu ↦ hS u (Finset.mem_insert_of_mem hu)
      let ψ : X → ℝ≥0∞ := fun w ↦ φ y + (ε : ℝ≥0∞) - d y w
      have hψ : IsWeight d ψ := (isCoweight_dist_left hd y).const_sub_isWeight _
      have hψnot : ¬ ∀ w, ψ w ≤ φ w := by
        intro hle
        have hle_y : φ y + (ε : ℝ≥0∞) ≤ φ y := by
          simpa only [ψ, hd.self y, tsub_zero] using hle y
        have hlt_y : φ y < φ y + (ε : ℝ≥0∞) :=
          ENNReal.lt_add_right (hS y (Finset.mem_insert_self y S)).ne (ENNReal.coe_pos.mpr hε).ne'
        exact hlt_y.not_ge hle_y
      refine ⟨fun w ↦ min (W w) (ψ w), hW.min hψ, ?_,
        fun w ↦ (min_le_left _ _).trans (hWε w), fun u hu w ↦ ?_⟩
      · intro hmin
        rcases hirr.2 W ψ hW hψ hmin with h1 | h2
        · exact hWnot h1
        · exact hψnot h2
      · rcases Finset.mem_insert.mp hu with rfl | huS
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hWS u huS w)
  obtain ⟨W, _, hWnot, hWε, hWF⟩ := haux F hF
  push Not at hWnot
  obtain ⟨z, hz⟩ := hWnot
  refine ⟨z, hz.trans_le (hWε z), fun y hy ↦ ?_⟩
  have hpos : 0 < φ y + (ε : ℝ≥0∞) - d y z :=
    zero_le.trans_lt (hz.trans_le (hWF y hy z))
  exact tsub_pos_iff_lt.mp hpos

private def idealApproxStep {X : Type u} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞)
    (p q : { p : X × Finset X × ℝ≥0 //
      0 < p.2.2 ∧ φ p.1 < (p.2.2 : ℝ≥0∞) ∧ ∀ y ∈ p.2.1, φ y < ⊤ }) : Prop :=
  p.1.2.1 ⊆ q.1.2.1 ∧ q.1.2.2 ≤ p.1.2.2 / 2 ∧
    d p.1.1 q.1.1 ≤ ((4 * (p.1.2.2 - q.1.2.2) : ℝ≥0) : ℝ≥0∞) ∧
    ∀ y ∈ p.1.2.1, d y q.1.1 < φ y + (q.1.2.2 : ℝ≥0∞)

private lemma nnreal_add_le_four_mul_sub {a b : ℝ≥0} (hb : b ≤ a / 2) :
    a + b ≤ 4 * (a - b) := by
  have hhalf : a / 2 ≤ a - b := by
    rw [le_tsub_iff_right (hb.trans (half_le_self zero_le))]
    exact (add_le_add le_rfl hb).trans_eq (add_halves a)
  calc
    a + b ≤ a + a / 2 := add_le_add le_rfl hb
    _ ≤ a + a := add_le_add le_rfl (half_le_self zero_le)
    _ = 4 * (a / 2) := by ring
    _ ≤ 4 * (a - b) := by gcongr

private lemma exists_idealApprox_upper {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {φ : X → ℝ≥0∞} (hinh : IsInhabitedWeight φ) (hirr : IsIrreducibleWeight d φ)
    (p₁ p₂ : { p : X × Finset X × ℝ≥0 //
      0 < p.2.2 ∧ φ p.1 < (p.2.2 : ℝ≥0∞) ∧ ∀ y ∈ p.2.1, φ y < ⊤ })
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ₁ : δ ≤ p₁.1.2.2 / 2) (hδ₂ : δ ≤ p₂.1.2.2 / 2) :
    ∃ r : { p : X × Finset X × ℝ≥0 //
        0 < p.2.2 ∧ φ p.1 < (p.2.2 : ℝ≥0∞) ∧ ∀ y ∈ p.2.1, φ y < ⊤ },
      idealApproxStep d φ p₁ r ∧ idealApproxStep d φ p₂ r ∧ r.1.2.2 = δ := by
  classical
  let F : Finset X := insert p₁.1.1 (insert p₂.1.1 (p₁.1.2.1 ∪ p₂.1.2.1))
  have hF : ∀ y ∈ F, φ y < ⊤ := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact p₁.2.2.1.trans ENNReal.coe_lt_top
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact p₂.2.2.1.trans ENNReal.coe_lt_top
      · rcases Finset.mem_union.mp hy with hy₁ | hy₂
        · exact p₁.2.2.2 y hy₁
        · exact p₂.2.2.2 y hy₂
  obtain ⟨z, hzφ, hzd⟩ := exists_small_and_near_of_isIrreducibleWeight hd hinh hirr F hF hδ
  refine ⟨⟨(z, F, δ), hδ, hzφ, hF⟩, ?_, ?_, rfl⟩
  · refine ⟨fun y hy ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ hy)),
      hδ₁, ?_, fun y hy ↦ hzd y (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)))⟩
    have hz1 : d p₁.1.1 z < φ p₁.1.1 + (δ : ℝ≥0∞) := hzd p₁.1.1 (Finset.mem_insert_self _ _)
    exact hz1.le.trans ((add_le_add p₁.2.2.1.le le_rfl).trans
      ((ENNReal.coe_add p₁.1.2.2 δ).symm.le.trans
        (ENNReal.coe_le_coe.mpr (nnreal_add_le_four_mul_sub hδ₁))))
  · refine ⟨fun y hy ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ hy)),
      hδ₂, ?_, fun y hy ↦ hzd y (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)))⟩
    have hz2 : d p₂.1.1 z < φ p₂.1.1 + (δ : ℝ≥0∞) :=
      hzd p₂.1.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact hz2.le.trans ((add_le_add p₂.2.2.1.le le_rfl).trans
      ((ENNReal.coe_add p₂.1.2.2 δ).symm.le.trans
        (ENNReal.coe_le_coe.mpr (nnreal_add_le_four_mul_sub hδ₂))))

/-- Every inhabited irreducible weight of a Lawvere metric space is a `[0, ∞]`-ideal. -/
theorem isWeightIdeal_of_isInhabited_of_isIrreducibleWeight {X : Type u} {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {φ : X → ℝ≥0∞} (hinh : IsInhabitedWeight φ)
    (hirr : IsIrreducibleWeight d φ) : IsWeightIdeal d φ := by
  classical
  let P : Type u := { p : X × Finset X × ℝ≥0 //
    0 < p.2.2 ∧ φ p.1 < (p.2.2 : ℝ≥0∞) ∧ ∀ y ∈ p.2.1, φ y < ⊤ }
  let leP : P → P → Prop := fun p q ↦ p = q ∨ idealApproxStep d φ p q
  let instPre : Preorder P :=
    { le := leP
      le_refl := fun p ↦ Or.inl rfl
      le_trans := fun p q r hpq hqr ↦ by
        rcases hpq with rfl | hpq
        · exact hqr
        · rcases hqr with rfl | hqr
          · exact Or.inr hpq
          · refine Or.inr ⟨hpq.1.trans hqr.1, hqr.2.1.trans (div_le_div_of_nonneg_right
              (hpq.2.1.trans (half_le_self zero_le)) (by norm_num)), ?_,
              fun y hy ↦ hqr.2.2.2 y (hpq.1 hy)⟩
            have htri : d p.1.1 r.1.1 ≤ d p.1.1 q.1.1 + d q.1.1 r.1.1 :=
              hd.triangle p.1.1 q.1.1 r.1.1
            have hqp : q.1.2.2 ≤ p.1.2.2 := hpq.2.1.trans (half_le_self zero_le)
            have hrq : r.1.2.2 ≤ q.1.2.2 := hqr.2.1.trans (half_le_self zero_le)
            have hnn : 4 * (p.1.2.2 - q.1.2.2) + 4 * (q.1.2.2 - r.1.2.2) =
                4 * (p.1.2.2 - r.1.2.2) := by
              rw [← mul_add, tsub_add_tsub_cancel hqp hrq]
            refine htri.trans ((add_le_add hpq.2.2.1 hqr.2.2.1).trans ?_)
            rw [← ENNReal.coe_add, hnn] }
  have hdir : @IsDirectedOrder P instPre.toLE :=
    ⟨fun p₁ p₂ ↦ by
      let δ : ℝ≥0 := min (p₁.1.2.2 / 2) (p₂.1.2.2 / 2)
      have hδ : 0 < δ := lt_min (half_pos p₁.2.1) (half_pos p₂.2.1)
      obtain ⟨r, hr₁, hr₂, _⟩ :=
        exists_idealApprox_upper hd hinh hirr p₁ p₂ hδ (min_le_left _ _) (min_le_right _ _)
      exact ⟨r, Or.inr hr₁, Or.inr hr₂⟩⟩
  have hne : Nonempty P := by
    obtain ⟨z, hz, _⟩ := exists_small_and_near_of_isIrreducibleWeight hd hinh hirr ∅
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) (ε := 1) zero_lt_one
    exact ⟨⟨(z, ∅, 1), zero_lt_one, hz, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩
  let net : P → X := fun p ↦ p.1.1
  have hfc : @IsForwardCauchy X P instPre d net := by
    rw [@isForwardCauchy_iff_forall_pos X P instPre d net]
    refine ⟨hdir, hne, fun ε hε ↦ ?_⟩
    have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
    obtain ⟨z, hz, _⟩ := exists_small_and_near_of_isIrreducibleWeight hd hinh hirr ∅
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) hε4
    let p : P := ⟨(z, ∅, ε / 4), hε4, hz, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    refine ⟨p, fun q r hpq hqr ↦ ?_⟩
    rcases hqr with rfl | hqr
    · simp [net, hd.self]
    · have hqle : q.1.2.2 ≤ p.1.2.2 := by
        rcases hpq with rfl | hpq
        · exact le_rfl
        · exact hpq.2.1.trans (half_le_self zero_le)
      have hnn : 4 * (q.1.2.2 - r.1.2.2) ≤ ε := by
        calc
          4 * (q.1.2.2 - r.1.2.2) ≤ 4 * q.1.2.2 := by gcongr; exact tsub_le_self
          _ ≤ 4 * (ε / 4) := by gcongr
          _ = ε := by ring
      exact hqr.2.2.1.trans (ENNReal.coe_le_coe.mpr hnn)
  refine ⟨hirr.isWeight, P, instPre, hdir, hne, net, hfc, funext fun y ↦ le_antisymm ?_ ?_⟩
  · refine le_iInf fun p ↦ ennreal_le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let δ' : ℝ≥0 := min (p.1.2.2 / 2) δ
    have hδ' : 0 < δ' := lt_min (half_pos p.2.1) hδ
    obtain ⟨q, hqp, _, hqtol⟩ :=
      exists_idealApprox_upper hd hinh hirr p p hδ' (min_le_left _ _) (min_le_left _ _)
    have hle_pq : instPre.le p q := Or.inr hqp
    have hq_le : d y q.1.1 ≤ @iSup ℝ≥0∞ P _ fun r ↦
        @iSup ℝ≥0∞ (instPre.le p r) _ fun _ ↦ d y (net r) :=
      le_iSup₂_of_le q hle_pq le_rfl
    have hq_val : φ q.1.1 ≤ (δ : ℝ≥0∞) := by
      refine q.2.2.1.le.trans (ENNReal.coe_le_coe.mpr ?_)
      rw [hqtol]
      exact min_le_right _ _
    exact ((hirr.isWeight y q.1.1).trans (add_le_add hq_val hq_le)).trans_eq (add_comm _ _)
  · rcases eq_or_lt_of_le (le_top : φ y ≤ ⊤) with htop | hlt_top
    · rw [htop]; exact le_top
    · refine ennreal_le_of_forall_pos_le_add fun ε hε ↦ ?_
      let F : Finset X := {y}
      have hF : ∀ u ∈ F, φ u < ⊤ := fun u hu ↦ by
        rw [Finset.mem_singleton.mp hu]; exact hlt_top
      obtain ⟨z, hzφ, hzd⟩ := exists_small_and_near_of_isIrreducibleWeight hd hinh hirr F hF hε
      let p : P := ⟨(z, F, ε), hε, hzφ, hF⟩
      refine (iInf_le (fun p' ↦ @iSup ℝ≥0∞ P _ fun q ↦
        @iSup ℝ≥0∞ (instPre.le p' q) _ fun _ ↦ d y (net q)) p).trans ?_
      refine iSup₂_le fun q hpq ↦ ?_
      rcases hpq with rfl | hpq
      · exact (hzd y (Finset.mem_singleton_self y)).le
      · have hqε : q.1.2.2 ≤ ε := hpq.2.1.trans (half_le_self zero_le)
        exact (hpq.2.2.2 y (Finset.mem_singleton_self y)).le.trans
          (add_le_add le_rfl (ENNReal.coe_le_coe.mpr hqε))

/-- The net weight limit of any forward Cauchy net indexed by a preorder in an arbitrary universe
`Type v` is a `[0, ∞]`-ideal (i.e., admits a representing forward Cauchy net in `Type u`). -/
theorem isWeightIdeal_of_isForwardCauchy {X : Type u} {I : Type v} [Preorder I]
    {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {x : I → X} (hx : IsForwardCauchy d x) :
    IsWeightIdeal d (netWeightLimit d x) :=
  isWeightIdeal_of_isInhabited_of_isIrreducibleWeight hd
    (isInhabitedWeight_netWeightLimit_of_isForwardCauchy hx)
    (isFlatWeight_netWeightLimit_of_isForwardCauchy hd hx).isIrreducibleWeight

/-- **Three-way characterization of `[0, ∞]`-ideals**: for a weight on a Lawvere metric space
`(X, d)`, being a `[0, ∞]`-ideal, being an inhabited irreducible weight, and being an inhabited
flat weight are equivalent. -/
theorem isWeightIdeal_tfae {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (φ : X → ℝ≥0∞) :
    List.TFAE
      [IsWeightIdeal d φ,
       IsInhabitedWeight φ ∧ IsIrreducibleWeight d φ,
       IsInhabitedWeight φ ∧ IsFlatWeight d φ] := by
  refine tfae_of_three ?_ ?_ ?_
  · rintro ⟨_, I, _, _, _, x, hx, rfl⟩
    exact ⟨isInhabitedWeight_netWeightLimit_of_isForwardCauchy hx,
      (isFlatWeight_netWeightLimit_of_isForwardCauchy hd hx).isIrreducibleWeight⟩
  · rintro ⟨hinh, hirr⟩
    have hid : IsWeightIdeal d φ :=
      isWeightIdeal_of_isInhabited_of_isIrreducibleWeight hd hinh hirr
    obtain ⟨_, I, _, _, _, x, hx, rfl⟩ := hid
    exact ⟨isInhabitedWeight_netWeightLimit_of_isForwardCauchy hx,
      isFlatWeight_netWeightLimit_of_isForwardCauchy hd hx⟩
  · rintro ⟨hinh, hflat⟩
    exact isWeightIdeal_of_isInhabited_of_isIrreducibleWeight hd hinh hflat.isIrreducibleWeight

lemma isWeightIdeal_iff_isInhabited_and_isIrreducible {X : Type u} {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {φ : X → ℝ≥0∞} :
    IsWeightIdeal d φ ↔ IsInhabitedWeight φ ∧ IsIrreducibleWeight d φ :=
  (isWeightIdeal_tfae hd φ).out 1 2

lemma isWeightIdeal_iff_isInhabited_and_isFlat {X : Type u} {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {φ : X → ℝ≥0∞} :
    IsWeightIdeal d φ ↔ IsInhabitedWeight φ ∧ IsFlatWeight d φ :=
  (isWeightIdeal_tfae hd φ).out 1 3

lemma IsWeightIdeal.isIrreducibleWeight {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal d φ) : IsIrreducibleWeight d φ :=
  ((isWeightIdeal_iff_isInhabited_and_isIrreducible hd).mp hφ).2

lemma IsWeightIdeal.isFlatWeight {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal d φ) : IsFlatWeight d φ :=
  ((isWeightIdeal_iff_isInhabited_and_isFlat hd).mp hφ).2

end IdealsAndCharacterizations

/-! ### 3. Backward Cauchy Nets, `[0, ∞]`-Filters, and Ideal/Filter Calculus -/

section FiltersAndCalculus

universe u v

/-- A net `x : I → X` is *backward Cauchy* in `(X, d)` if it is forward Cauchy in
`(X, lawvereOp d)`. -/
def IsBackwardCauchy {X I : Type*} [Preorder I] (d : X → X → ℝ≥0∞) (x : I → X) : Prop :=
  IsForwardCauchy (lawvereOp d) x

/-- Definitional equation for `IsBackwardCauchy`. -/
lemma isBackwardCauchy_def {X I : Type*} [Preorder I] (d : X → X → ℝ≥0∞) (x : I → X) :
    IsBackwardCauchy d x = IsForwardCauchy (lawvereOp d) x := rfl

lemma isBackwardCauchy_iff_isForwardCauchy_lawvereOp {X I : Type*} [Preorder I]
    {d : X → X → ℝ≥0∞} {x : I → X} :
    IsBackwardCauchy d x ↔ IsForwardCauchy (lawvereOp d) x := Iff.rfl

lemma isForwardCauchy_lawvereOp_iff {X I : Type*} [Preorder I]
    {d : X → X → ℝ≥0∞} {x : I → X} :
    IsForwardCauchy (lawvereOp d) x ↔ IsBackwardCauchy d x := Iff.rfl

/-- Unpacked characterization of `IsBackwardCauchy`. -/
@[simp, grind =]
lemma isBackwardCauchy_iff {X I : Type*} [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X} :
    IsBackwardCauchy d x ↔ IsDirectedOrder I ∧ Nonempty I ∧
      ⨅ i : I, ⨆ (j : I) (_ : i ≤ j) (k : I) (_ : j ≤ k), d (x k) (x j) = 0 := by
  simp only [isBackwardCauchy_iff_isForwardCauchy_lawvereOp, isForwardCauchy_iff, lawvereOp_apply]

/-- Non-strict `ε`-characterization of backward Cauchy nets. -/
theorem isBackwardCauchy_iff_forall_pos {X I : Type*} [Preorder I] {d : X → X → ℝ≥0∞}
    {x : I → X} :
    IsBackwardCauchy d x ↔ IsDirectedOrder I ∧ Nonempty I ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ i : I, ∀ j k : I, i ≤ j → j ≤ k → d (x k) (x j) ≤ (ε : ℝ≥0∞) := by
  simp only [isBackwardCauchy_iff_isForwardCauchy_lawvereOp, isForwardCauchy_iff_forall_pos,
    lawvereOp_apply]

/-- The *net coweight limit* of a net `x : I → X` in `(X, d)`, defined dual to `netWeightLimit`
by `netCoweightLimit d x y = ⨅ i, ⨆ (j ≥ i), d (x j) y`. -/
noncomputable def netCoweightLimit {X I : Type*} [LE I] (d : X → X → ℝ≥0∞) (x : I → X) (y : X) :
    ℝ≥0∞ :=
  netWeightLimit (lawvereOp d) x y

/-- Definitional equation for `netCoweightLimit`. -/
lemma netCoweightLimit_def {X I : Type*} [LE I] (d : X → X → ℝ≥0∞) (x : I → X) (y : X) :
    netCoweightLimit d x y = netWeightLimit (lawvereOp d) x y := rfl

lemma netCoweightLimit_eq_netWeightLimit_lawvereOp {X I : Type*} [LE I]
    (d : X → X → ℝ≥0∞) (x : I → X) :
    netCoweightLimit d x = netWeightLimit (lawvereOp d) x := rfl

/-- The net coweight limit of any net in a Lawvere metric space is a coweight. -/
theorem isCoweight_netCoweightLimit {X I : Type*} [LE I] {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) (x : I → X) : IsCoweight d (netCoweightLimit d x) :=
  isWeight_lawvereOp_iff.mp (isWeight_netWeightLimit hd.lawvereOp x)

/-- The net coweight limit of any backward Cauchy net is an inhabited coweight. -/
theorem isInhabitedWeight_netCoweightLimit_of_isBackwardCauchy {X I : Type*} [Preorder I]
    {d : X → X → ℝ≥0∞} {x : I → X} (hx : IsBackwardCauchy d x) :
    IsInhabitedWeight (netCoweightLimit d x) :=
  isInhabitedWeight_netWeightLimit_of_isForwardCauchy hx

/-- Pairing a weight `φ` with the net coweight limit of a backward Cauchy net equals the
asymptotic supremum `⨅ i, ⨆ (j ≥ i), φ (x j)`. -/
theorem fork_weight_netCoweightLimit {X I : Type*} [Preorder I] {d : X → X → ℝ≥0∞} {x : I → X}
    (hx : IsBackwardCauchy d x) {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) :
    fork φ (netCoweightLimit d x) = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), φ (x j) :=
  (fork_comm φ _).trans
    (fork_netWeightLimit_coweight hx (isCoweight_lawvereOp_iff.mpr hφ))

/-- A coweight `lam : X → ℝ≥0∞` is a *`[0, ∞]`-filter* of `(X, d)` if it is a `[0, ∞]`-ideal of
`(X, lawvereOp d)`. -/
def IsWeightFilter {X : Type u} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) : Prop :=
  IsWeightIdeal (lawvereOp d) lam

/-- Definitional equation for `IsWeightFilter`. -/
lemma isWeightFilter_def {X : Type u} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) :
    IsWeightFilter d lam = IsWeightIdeal (lawvereOp d) lam := rfl

/-- Characterization of `IsWeightFilter` via `IsWeightIdeal` on `lawvereOp d`. -/
lemma isWeightFilter_iff {X : Type u} {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsWeightFilter d lam ↔ IsWeightIdeal (lawvereOp d) lam := Iff.rfl

/-- Unpacked characterization of `IsWeightFilter` in terms of backward Cauchy nets. -/
theorem isWeightFilter_iff_exists_isBackwardCauchy {X : Type u} {d : X → X → ℝ≥0∞}
    {lam : X → ℝ≥0∞} :
    IsWeightFilter d lam ↔ IsCoweight d lam ∧
      ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (x : I → X),
        IsBackwardCauchy d x ∧ lam = netCoweightLimit d x := by
  simp only [isWeightFilter_iff, isWeightIdeal_iff, isWeight_lawvereOp_iff,
    isForwardCauchy_lawvereOp_iff, netCoweightLimit_eq_netWeightLimit_lawvereOp]

lemma IsWeightFilter.isCoweight {X : Type u} {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞}
    (hlam : IsWeightFilter d lam) : IsCoweight d lam :=
  isWeight_lawvereOp_iff.mp hlam.isWeight

lemma IsWeightFilter.isInhabitedWeight {X : Type u} {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞}
    (hlam : IsWeightFilter d lam) : IsInhabitedWeight lam :=
  IsWeightIdeal.isInhabitedWeight hlam

/-- A coweight `lam` of `(X, d)` is *irreducible* if whenever `min (lam₁ x) (lam₂ x) ≤ lam x` for
all `x` with `lam₁, lam₂` coweights, either `∀ x, lam₁ x ≤ lam x` or `∀ x, lam₂ x ≤ lam x`. -/
def IsIrreducibleCoweight {X : Type*} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) : Prop :=
  IsCoweight d lam ∧ ∀ lam₁ lam₂ : X → ℝ≥0∞, IsCoweight d lam₁ → IsCoweight d lam₂ →
    (∀ x, min (lam₁ x) (lam₂ x) ≤ lam x) → (∀ x, lam₁ x ≤ lam x) ∨ (∀ x, lam₂ x ≤ lam x)

lemma isIrreducibleCoweight_def {X : Type*} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) :
    IsIrreducibleCoweight d lam = (IsCoweight d lam ∧ ∀ lam₁ lam₂ : X → ℝ≥0∞,
      IsCoweight d lam₁ → IsCoweight d lam₂ →
      (∀ x, min (lam₁ x) (lam₂ x) ≤ lam x) → (∀ x, lam₁ x ≤ lam x) ∨ (∀ x, lam₂ x ≤ lam x)) := rfl

lemma isIrreducibleCoweight_iff {X : Type*} {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsIrreducibleCoweight d lam ↔ IsCoweight d lam ∧ ∀ lam₁ lam₂ : X → ℝ≥0∞,
      IsCoweight d lam₁ → IsCoweight d lam₂ →
      (∀ x, min (lam₁ x) (lam₂ x) ≤ lam x) →
      (∀ x, lam₁ x ≤ lam x) ∨ (∀ x, lam₂ x ≤ lam x) := Iff.rfl

/-- `IsIrreducibleWeight` on `lawvereOp d` is equivalent to `IsIrreducibleCoweight` on `d`. -/
theorem isIrreducibleWeight_lawvereOp_iff {X : Type*} {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsIrreducibleWeight (lawvereOp d) lam ↔ IsIrreducibleCoweight d lam := by
  simp only [isIrreducibleWeight_iff, isIrreducibleCoweight_iff, isWeight_lawvereOp_iff]

/-- A coweight `lam` of `(X, d)` is *flat* if `fork (fun x ↦ max (φ₁ x) (φ₂ x)) lam =
max (fork φ₁ lam) (fork φ₂ lam)` for all weights `φ₁, φ₂`. -/
def IsFlatCoweight {X : Type*} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) : Prop :=
  IsCoweight d lam ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsWeight d φ₁ → IsWeight d φ₂ →
    fork (fun x ↦ max (φ₁ x) (φ₂ x)) lam = max (fork φ₁ lam) (fork φ₂ lam)

lemma isFlatCoweight_def {X : Type*} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) :
    IsFlatCoweight d lam = (IsCoweight d lam ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsWeight d φ₁ → IsWeight d φ₂ →
      fork (fun x ↦ max (φ₁ x) (φ₂ x)) lam = max (fork φ₁ lam) (fork φ₂ lam)) := rfl

lemma isFlatCoweight_iff {X : Type*} {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsFlatCoweight d lam ↔ IsCoweight d lam ∧ ∀ φ₁ φ₂ : X → ℝ≥0∞, IsWeight d φ₁ → IsWeight d φ₂ →
      fork (fun x ↦ max (φ₁ x) (φ₂ x)) lam = max (fork φ₁ lam) (fork φ₂ lam) := Iff.rfl

/-- `IsFlatWeight` on `lawvereOp d` is equivalent to `IsFlatCoweight` on `d`. -/
theorem isFlatWeight_lawvereOp_iff {X : Type*} {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsFlatWeight (lawvereOp d) lam ↔ IsFlatCoweight d lam := by
  simp only [isFlatWeight_iff, isFlatCoweight_iff, isWeight_lawvereOp_iff,
    isCoweight_lawvereOp_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun φ₁ φ₂ _ _ ↦ ?_
  simp only [fork_comm lam]

/-- The net coweight limit of any backward Cauchy net (over any index universe `Type v`) is a
`[0, ∞]`-filter. -/
theorem isWeightFilter_of_isBackwardCauchy {X : Type u} {I : Type v} [Preorder I]
    {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {x : I → X} (hx : IsBackwardCauchy d x) :
    IsWeightFilter d (netCoweightLimit d x) :=
  isWeightIdeal_of_isForwardCauchy hd.lawvereOp hx

/-- **Three-way characterization of `[0, ∞]`-filters**: dual to `isWeightIdeal_tfae`. -/
theorem isWeightFilter_tfae {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (lam : X → ℝ≥0∞) :
    List.TFAE
      [IsWeightFilter d lam,
       IsInhabitedWeight lam ∧ IsIrreducibleCoweight d lam,
       IsInhabitedWeight lam ∧ IsFlatCoweight d lam] := by
  simpa only [isWeightFilter_iff, isIrreducibleWeight_lawvereOp_iff,
    isFlatWeight_lawvereOp_iff] using isWeightIdeal_tfae hd.lawvereOp lam

lemma isWeightFilter_iff_isInhabited_and_isIrreducible {X : Type u} {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {lam : X → ℝ≥0∞} :
    IsWeightFilter d lam ↔ IsInhabitedWeight lam ∧ IsIrreducibleCoweight d lam :=
  (isWeightFilter_tfae hd lam).out 1 2

lemma isWeightFilter_iff_isInhabited_and_isFlat {X : Type u} {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {lam : X → ℝ≥0∞} :
    IsWeightFilter d lam ↔ IsInhabitedWeight lam ∧ IsFlatCoweight d lam :=
  (isWeightFilter_tfae hd lam).out 1 3

/-- Every representable weight `yonedaMap d x` is a `[0, ∞]`-ideal. -/
theorem isWeightIdeal_yonedaMap {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (x : X) : IsWeightIdeal d (yonedaMap d x) := by
  refine (isWeightIdeal_iff_isInhabited_and_isFlat hd).mpr
    ⟨isInhabitedWeight_yonedaMap hd x, isWeight_yonedaMap hd x, fun lam₁ lam₂ h₁ h₂ ↦ ?_⟩
  rw [fork_yonedaMap_coweight hd x (h₁.max h₂),
    fork_yonedaMap_coweight hd x h₁,
    fork_yonedaMap_coweight hd x h₂]

/-- Every representable coweight `fun y ↦ d x y` is a `[0, ∞]`-filter. -/
theorem isWeightFilter_dist_left {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (x : X) : IsWeightFilter d (fun y ↦ d x y) := by
  simpa only [isWeightFilter_iff, yonedaMap_def, lawvereOp_apply] using
    isWeightIdeal_yonedaMap hd.lawvereOp x

/-- The weight `idealWeight d D y = ⨅ x : D, d y x.1` induced by a subset `D : Set X`. -/
noncomputable def idealWeight {X : Type*} (d : X → X → ℝ≥0∞) (D : Set X) (y : X) : ℝ≥0∞ :=
  ⨅ x : D, d y x.1

/-- Definitional equation for `idealWeight`. -/
lemma idealWeight_def {X : Type*} (d : X → X → ℝ≥0∞) (D : Set X) (y : X) :
    idealWeight d D y = ⨅ x : D, d y x.1 := rfl

/-- For any subset `D : Set X`, `idealWeight d D` is a weight of `(X, d)`. -/
theorem isWeight_idealWeight {X : Type*} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (D : Set X) : IsWeight d (idealWeight d D) := by
  have h : IsWeight d (fun y ↦ ⨅ x : D, d y x.1) :=
    isWeight_iInf_apply fun x : D ↦ isWeight_dist_right hd x.1
  exact fun y₁ y₂ ↦ h.le_add y₁ y₂

/-- For any nonempty upward-directed subset `D : Set X` in `specializationPreorder d hd` (in
particular, any order ideal), `idealWeight d D` is a `[0, ∞]`-ideal of `(X, d)`. -/
theorem isWeightIdeal_idealWeight {X : Type u} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {D : Set X} (hDne : D.Nonempty) (hDdir : DirectedOn (specializationLE d) D) :
    IsWeightIdeal d (idealWeight d D) := by
  let instPre : Preorder D :=
    { le := fun a b ↦ specializationLE d a.1 b.1
      le_refl := fun a ↦ specializationLE_refl hd a.1
      le_trans := fun _ _ _ ↦ specializationLE_trans hd }
  have hdir : @IsDirectedOrder D instPre.toLE :=
    ⟨fun a b ↦ let ⟨c, hc, hac, hbc⟩ := hDdir a.1 a.2 b.1 b.2; ⟨⟨c, hc⟩, hac, hbc⟩⟩
  have hne : Nonempty D := hDne.to_subtype
  have hfc : @IsForwardCauchy X D instPre d Subtype.val := by
    refine ⟨hdir, hne, nonpos_iff_eq_zero.mp ?_⟩
    refine (iInf_le _ (Classical.arbitrary D)).trans
      (iSup₂_le fun j _ ↦ iSup₂_le fun k hjk ↦ (specializationLE_iff.mp hjk).le)
  refine ⟨isWeight_idealWeight hd D, D, instPre, hdir, hne, Subtype.val, hfc, funext fun y ↦ ?_⟩
  rw [idealWeight_def, @netWeightLimit_def X D instPre.toLE]
  refine iInf_congr fun i ↦ le_antisymm ?_ ?_
  · exact le_iSup₂_of_le i (instPre.le_refl i) le_rfl
  · refine iSup₂_le fun j hij ↦ ?_
    have hij0 : d i.1 j.1 = 0 := specializationLE_iff.mp hij
    exact (hd.triangle y i.1 j.1).trans_eq (by rw [hij0, add_zero])

/-- Pairing a pushed-forward function `pushWeight dY f φ` with a coweight `lam` on `(Y, dY)`
equals pairing `φ` with `pullWeight f lam`. -/
theorem fork_pushWeight_coweight {X Y : Type*} {dY : Y → Y → ℝ≥0∞} (hdY : IsLawvereMetric dY)
    (f : X → Y) (φ : X → ℝ≥0∞) {lam : Y → ℝ≥0∞} (hlam : IsCoweight dY lam) :
    fork (pushWeight dY f φ) lam = fork φ (pullWeight f lam) := by
  simp only [fork_def, pushWeight_def, pullWeight_apply, ENNReal.iInf_add]
  rw [iInf_comm]
  refine iInf_congr fun x ↦ ?_
  simp only [add_assoc, ← ENNReal.add_iInf]
  refine congrArg (φ x + ·) (le_antisymm
    ((iInf_le (fun y ↦ dY y (f x) + lam y) (f x)).trans_eq (by rw [hdY.self (f x), zero_add]))
    (le_iInf fun y ↦ (hlam y (f x)).trans_eq (add_comm _ _)))

/-- Non-expansive pushforwards preserve `[0, ∞]`-ideals. -/
theorem IsWeightIdeal.pushWeight {X : Type u} {Y : Type v} {dX : X → X → ℝ≥0∞}
    {dY : Y → Y → ℝ≥0∞} (hdY : IsLawvereMetric dY) {f : X → Y}
    (hf : IsNonExpansive dX dY f) {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal dX φ) :
    IsWeightIdeal dY (LawvereMetric.pushWeight dY f φ) := by
  obtain ⟨_, I, _, _, _, x, hx, rfl⟩ := hφ
  have heq : LawvereMetric.pushWeight dY f (netWeightLimit dX x) =
      netWeightLimit dY (f ∘ x) := funext fun y ↦ by
    have hlam : IsCoweight dX (fun a ↦ dY y (f a)) := fun a₁ a₂ ↦
      (hdY.triangle y (f a₁) (f a₂)).trans (add_le_add le_rfl (hf a₁ a₂))
    simpa only [pushWeight_def, fork_def, netWeightLimit_def, Function.comp_apply] using
      fork_netWeightLimit_coweight hx hlam
  rw [heq]
  exact isWeightIdeal_of_isForwardCauchy hdY (hf.isForwardCauchy hx)

end FiltersAndCalculus

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- On `(ℕ, fun m n ↦ if m ≤ n then 0 else ⊤)`, the constant zero function is a `[0, ∞]`-ideal
that is not representable. -/
theorem isWeightIdeal_const_zero_natLe :
    IsLawvereMetric (fun m n : ℕ ↦ if m ≤ n then (0 : ℝ≥0∞) else ⊤) ∧
      IsWeightIdeal (fun m n : ℕ ↦ if m ≤ n then (0 : ℝ≥0∞) else ⊤) (fun _ ↦ 0) ∧
      ¬ ∃ n : ℕ, yonedaMap (fun m n : ℕ ↦ if m ≤ n then (0 : ℝ≥0∞) else ⊤) n = fun _ ↦ 0 := by
  let d : ℕ → ℕ → ℝ≥0∞ := fun m n ↦ if m ≤ n then 0 else ⊤
  have hd : IsLawvereMetric d :=
    { self := fun n ↦ by simp [d]
      triangle := fun m n k ↦ by
        by_cases hmn : m ≤ n <;> by_cases hnk : n ≤ k
        · simp [d, hmn.trans hnk]
        · simp [d, hnk]
        · simp [d, hmn]
        · simp [d, hmn] }
  have hfc : IsForwardCauchy d id := by
    refine ⟨inferInstance, inferInstance, nonpos_iff_eq_zero.mp ?_⟩
    refine (iInf_le _ 0).trans (iSup₂_le fun j _ ↦ iSup₂_le fun k hjk ↦ ?_)
    simp [d, hjk]
  have hid : IsWeightIdeal d (fun _ ↦ 0) := by
    refine ⟨isWeight_const d 0, ℕ, inferInstance, inferInstance, inferInstance, id, hfc,
      funext fun m ↦ le_antisymm zero_le ?_⟩
    refine (iInf_le (fun i ↦ ⨆ (j : ℕ) (_ : i ≤ j), d m j) m).trans ?_
    refine iSup₂_le fun j hmj ↦ ?_
    simp [d, hmj]
  refine ⟨hd, hid, fun ⟨n, hn⟩ ↦ ?_⟩
  have hval := congrFun hn (n + 1)
  have hnot : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
  simp only [yonedaMap_apply] at hval
  change (if n + 1 ≤ n then (0 : ℝ≥0∞) else ⊤) = 0 at hval
  simp only [hnot, ↓reduceIte] at hval
  exact ENNReal.top_ne_zero hval

/-- On `Bool` with the discrete metric `fun a b ↦ if a = b then 0 else ⊤`, the constant zero
function is an inhabited weight that is neither irreducible nor a `[0, ∞]`-ideal. -/
theorem not_isIrreducibleWeight_const_zero_boolDiscrete :
    IsLawvereMetric (fun a b : Bool ↦ if a = b then (0 : ℝ≥0∞) else ⊤) ∧
      IsInhabitedWeight (fun _ : Bool ↦ (0 : ℝ≥0∞)) ∧
      IsWeight (fun a b : Bool ↦ if a = b then (0 : ℝ≥0∞) else ⊤) (fun _ ↦ 0) ∧
      ¬ IsIrreducibleWeight (fun a b : Bool ↦ if a = b then (0 : ℝ≥0∞) else ⊤) (fun _ ↦ 0) ∧
      ¬ IsWeightIdeal (fun a b : Bool ↦ if a = b then (0 : ℝ≥0∞) else ⊤) (fun _ ↦ 0) := by
  let d : Bool → Bool → ℝ≥0∞ := fun a b ↦ if a = b then 0 else ⊤
  have hd : IsLawvereMetric d :=
    { self := fun a ↦ by simp [d]
      triangle := fun a b c ↦ by
        cases a <;> cases b <;> cases c <;> simp [d] }
  have hinh : IsInhabitedWeight (fun _ : Bool ↦ (0 : ℝ≥0∞)) := by
    rw [isInhabitedWeight_iff_iInf_eq_zero]
    simp
  have hw : IsWeight d (fun _ ↦ 0) := isWeight_const d 0
  have hnot_irr : ¬ IsIrreducibleWeight d (fun _ ↦ 0) := by
    intro hirr
    have h1 : IsWeight d (yonedaMap d true) := isWeight_yonedaMap hd true
    have h2 : IsWeight d (yonedaMap d false) := isWeight_yonedaMap hd false
    have hmin : ∀ b : Bool, min (yonedaMap d true b) (yonedaMap d false b) ≤ 0 := by
      intro b; cases b <;> simp [d]
    rcases hirr.2 _ _ h1 h2 hmin with ht | hf
    · have hfalse := ht false
      simp [d] at hfalse
    · have htrue := hf true
      simp [d] at htrue
  refine ⟨hd, hinh, hw, hnot_irr, fun hid ↦ hnot_irr (hid.isIrreducibleWeight hd)⟩

end Witnesses

end LawvereMetric
