module

public import PaperLib.Analysis.PolyhedralBanach.Subdivision
public import PaperLib.Combinatorics.OrderPolytope.ChainPolytope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Fourier's Switch Operation on Chain-Order Polytopes

This module develops Fourier's switch operation passing from the chain-order polytope
$\mathcal{O}_I(P)$ to $\mathcal{O}_{I \cup \{q\}}(P)$ at a minimal element $q \in P \setminus I$:
the base polytope $B = \mathcal{O}_I(P \setminus \{q\})$, the coordinate-splitting affine
equivalence, the piecewise-affine lower and upper bounding functions $L$ and $U$, the fiber
descriptions of $\mathcal{O}_I(P)$ and $\mathcal{O}_{I \cup \{q\}}(P)$ over $B$, the induced
polyhedral subdivisions $\mathcal{S}$, $\mathcal{T}$, and $\mathcal{R} = \mathcal{S} \vee
\mathcal{T}$, and Fourier's transversality theorem showing that $\mathcal{S}$ and $\mathcal{T}$
meet transversely relative to every nonempty face of $B$.

## Main declarations

- `Order.switchInsert`, `Order.switchInsert_def`, `Order.mem_switchInsert_iff`,
  `Order.switchBaseIdeal`, `Order.switchBaseIdeal_def`, `Order.mem_switchBaseIdeal_iff`,
  `Order.switchBase`, `Order.switchBase_def`, `Order.mem_switchBase_iff`,
  `Order.switchBase_nonempty`, `Order.isPolytope_switchBase`, `Order.affineDim_switchBase`,
  `Order.switchCoordEquiv`, `Order.switchCoordEquiv_apply`, `Order.switchCoordEquiv_symm_apply`,
  `Order.switchCoordEquiv_symm_apply_self`, `Order.switchCoordEquiv_symm_apply_of_ne`: base poset
  ideal, $(n - 1)$-dimensional base polytope, and coordinate-splitting affine equivalence.
- `Order.SwitchLowerChain`, `Order.SwitchUpperIndex`, `Order.switchLowerAff`,
  `Order.switchLowerAff_apply`, `Order.switchUpperAff`, `Order.switchUpperAff_none`,
  `Order.switchUpperAff_some`, `Order.switchL`, `Order.switchU`, `Order.switchL_def`,
  `Order.switchU_def`, `Order.switchLowerAff_le_switchL`, `Order.exists_eq_switchL`,
  `Order.switchL_le_iff`, `Order.switchU_le_switchUpperAff`, `Order.exists_eq_switchU`,
  `Order.le_switchU_iff`, `Order.switchL_nonneg`, `Order.switchU_le_one`,
  `Order.switchL_le_switchU`, `Order.switchL_eq_zero_of_forall_not_lt`,
  `Order.switchU_eq_one_of_forall_not_gt`: lower and upper affine families and piecewise-affine
  bounding functions $L$ and $U$ on the switch base.
- `Order.image_switchCoordEquiv_chainOrderPolytope`,
  `Order.image_switchCoordEquiv_chainOrderPolytope_insert`: fiber descriptions of
  $\mathcal{O}_I(P)$ and $\mathcal{O}_{I \cup \{q\}}(P)$ over `Order.switchBase P I q`.
- `Order.switchS`, `Order.switchT`, `Order.switchR`, `Order.switchS_def`, `Order.switchT_def`,
  `Order.switchR_def`, `Order.isPolyhedralSubdivision_switchS`,
  `Order.isPolyhedralSubdivision_switchT`, `Order.isPolyhedralSubdivision_switchR`,
  `Order.switchS_eq_nonemptyFacesFinset_of_forall_not_lt`,
  `Order.switchT_eq_nonemptyFacesFinset_of_forall_not_gt`: the max-, min-, and common-refinement
  subdivisions $\mathcal{S}$, $\mathcal{T}$, and $\mathcal{R}$ of the switch base.
- `Order.areTransverseSubdivisions_switch`: Fourier's transversality theorem for $\mathcal{S}$ and
  $\mathcal{T}$ relative to the faces of $B$.
- Concrete witnesses on `Fin 2`: `Order.switchBase_fin_two_mem`,
  `Order.switchBase_fin_two_notMem`, `Order.areTransverseSubdivisions_switch_fin_two`.
-/

@[expose] public section

open Set Finset Filter Topology

namespace Order

/-! ### Switch ideal, base polytope, and coordinate-splitting equivalence -/

section SwitchSetup

variable {P : Type*} [PartialOrder P]

/-- Adjoining a minimal element `q` outside an order ideal `I` (`∀ p, p < q → p ∈ I`) produces
a new lower set `I ∪ {q}`. -/
def switchInsert (I : LowerSet P) (q : P) (hq : ∀ p, p < q → p ∈ I) : LowerSet P where
  carrier := insert q (I : Set P)
  lower' := by
    rintro a b hba (rfl | haI)
    · exact (eq_or_lt_of_le hba).elim (· ▸ Or.inl rfl) fun hlt ↦ Or.inr (hq b hlt)
    · exact Or.inr (I.lower hba haI)

/-- Definitional characterization of the carrier of `Order.switchInsert`. -/
theorem switchInsert_def (I : LowerSet P) (q : P) (hq : ∀ p, p < q → p ∈ I) :
    (switchInsert I q hq : Set P) = insert q (I : Set P) := rfl

@[simp, grind =] lemma mem_switchInsert_iff {I : LowerSet P} {q : P}
    {hq : ∀ p, p < q → p ∈ I} {p : P} :
    p ∈ switchInsert I q hq ↔ p = q ∨ p ∈ I := Iff.rfl

/-- Restriction of a lower set `I : LowerSet P` to the subposet `{p : P // p ≠ q}`. -/
def switchBaseIdeal (I : LowerSet P) (q : P) : LowerSet {p : P // p ≠ q} where
  carrier := {p | p.1 ∈ I}
  lower' _ _ hba ha := I.lower hba ha

/-- Definitional characterization of the carrier of `Order.switchBaseIdeal`. -/
theorem switchBaseIdeal_def (I : LowerSet P) (q : P) :
    (switchBaseIdeal I q : Set {p : P // p ≠ q}) = {p | p.1 ∈ I} := rfl

@[simp, grind =] lemma mem_switchBaseIdeal_iff {I : LowerSet P} {q : P}
    {p : {p : P // p ≠ q}} :
    p ∈ switchBaseIdeal I q ↔ p.1 ∈ I := Iff.rfl

end SwitchSetup

section SwitchBase

variable (P : Type*) [PartialOrder P]

/-- The **switch base** $B = \mathcal{O}_I(P \setminus \{q\})$ of the switch at `q` from the
order ideal `I`. -/
def switchBase (I : LowerSet P) (q : P) : Set ({p : P // p ≠ q} → ℝ) :=
  chainOrderPolytope {p : P // p ≠ q} (switchBaseIdeal I q)

/-- Definitional characterization of `Order.switchBase`. -/
theorem switchBase_def (I : LowerSet P) (q : P) :
    switchBase P I q = chainOrderPolytope {p : P // p ≠ q} (switchBaseIdeal I q) := rfl

variable {P} in
@[simp, grind =] lemma mem_switchBase_iff {I : LowerSet P} {q : P}
    {u : {p : P // p ≠ q} → ℝ} :
    u ∈ switchBase P I q ↔ u ∈ chainOrderPolytope {p : P // p ≠ q} (switchBaseIdeal I q) := Iff.rfl

/-- The switch base `Order.switchBase P I q` is nonempty. -/
theorem switchBase_nonempty (I : LowerSet P) (q : P) : (switchBase P I q).Nonempty :=
  chainOrderPolytope_nonempty {p : P // p ≠ q} (switchBaseIdeal I q)

/-- For a finite poset `P`, `Order.switchBase P I q` is a convex polytope. -/
theorem isPolytope_switchBase [Finite P] (I : LowerSet P) (q : P) :
    Convex.IsPolytope (switchBase P I q) :=
  isPolytope_chainOrderPolytope {p : P // p ≠ q} (switchBaseIdeal I q)

/-- For a finite poset `P`, the switch base `Order.switchBase P I q` has affine dimension
`Fintype.card P - 1`, stated additively as `affineDim (switchBase P I q) + 1 = Fintype.card P`. -/
theorem affineDim_switchBase [Fintype P] (I : LowerSet P) (q : P) :
    Convex.affineDim (switchBase P I q) + 1 = Fintype.card P := by
  classical
  rw [switchBase_def, affineDim_chainOrderPolytope]
  have h := Fintype.card_subtype_compl (fun p : P ↦ p = q)
  have h1 : Fintype.card {x : P // x = q} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨q⟩
  have hcard : Fintype.card {x : P // ¬ x = q} = Fintype.card {p : P // p ≠ q} := rfl
  rw [h1, hcard] at h
  omega

end SwitchBase

section SwitchCoordEquiv

variable (P : Type*) [DecidableEq P]

/-- Coordinate-splitting affine equivalence `(P → ℝ) ≃ᵃ[ℝ] ({p : P // p ≠ q} → ℝ) × ℝ`
separating the coordinate at `q` from the remaining coordinates. -/
def switchCoordEquiv (q : P) : (P → ℝ) ≃ᵃ[ℝ] ({p : P // p ≠ q} → ℝ) × ℝ :=
  ({ toFun := fun v ↦ (fun p ↦ v p.1, v q)
     invFun := fun p r ↦ if h : r = q then p.2 else p.1 ⟨r, h⟩
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     left_inv := fun v ↦ by funext r; by_cases h : r = q <;> simp [h]
     right_inv := fun p ↦ Prod.ext (funext fun r ↦ by simp [r.2]) (by simp) } :
    (P → ℝ) ≃ₗ[ℝ] ({p : P // p ≠ q} → ℝ) × ℝ).toAffineEquiv

@[simp, grind =] lemma switchCoordEquiv_apply (q : P) (v : P → ℝ) :
    switchCoordEquiv P q v = (fun p ↦ v p.1, v q) := rfl

@[simp, grind =] lemma switchCoordEquiv_symm_apply (q : P)
    (p : ({p : P // p ≠ q} → ℝ) × ℝ) (r : P) :
    (switchCoordEquiv P q).symm p r = if h : r = q then p.2 else p.1 ⟨r, h⟩ := rfl

lemma switchCoordEquiv_symm_apply_self (q : P) (p : ({p : P // p ≠ q} → ℝ) × ℝ) :
    (switchCoordEquiv P q).symm p q = p.2 := by simp

lemma switchCoordEquiv_symm_apply_of_ne (q : P) (p : ({p : P // p ≠ q} → ℝ) × ℝ)
    {r : P} (h : r ≠ q) :
    (switchCoordEquiv P q).symm p r = p.1 ⟨r, h⟩ := by simp [h]

end SwitchCoordEquiv

/-! ### Lower and upper affine families and piecewise-affine bounds $L$ and $U$ -/

section SwitchLU

variable (P : Type*) [PartialOrder P]

/-- Chains in `I` lying strictly below `q`, viewed as finite subsets of `{p : P // p ≠ q}`. -/
def SwitchLowerChain (I : LowerSet P) (q : P) : Type _ :=
  {K : Finset {p : P // p ≠ q} //
    (∀ p ∈ K, p.1 ∈ I ∧ p.1 < q) ∧ IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})}

/-- Index type for the upper bounding affine family $U(u) = \min(\{y_r : r > q\} \cup \{1\})$:
`none` represents the constant functional `1` and `some r` represents the coordinate `y_r`. -/
def SwitchUpperIndex (q : P) : Type _ := Option {r : {p : P // p ≠ q} // q < r.1}

instance instNonemptySwitchLowerChain (I : LowerSet P) (q : P) :
    Nonempty (SwitchLowerChain P I q) :=
  ⟨⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩⟩

instance instNonemptySwitchUpperIndex (q : P) : Nonempty (SwitchUpperIndex P q) := ⟨none⟩

instance instFiniteSwitchLowerChain [Finite P] (I : LowerSet P) (q : P) :
    Finite (SwitchLowerChain P I q) := by unfold SwitchLowerChain; infer_instance

instance instFiniteSwitchUpperIndex [Finite P] (q : P) :
    Finite (SwitchUpperIndex P q) := by unfold SwitchUpperIndex; infer_instance

/-- The chain-sum affine functional $\ell_K(u) = \sum_{p \in K} u_p$ for `K : SwitchLowerChain`. -/
def switchLowerAff (I : LowerSet P) (q : P) (K : SwitchLowerChain P I q) :
    ({p : P // p ≠ q} → ℝ) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun u ↦ ∑ p ∈ K.1, u p
     map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
     map_smul' := fun c u ↦ by simp [Finset.mul_sum] } :
    ({p : P // p ≠ q} → ℝ) →ₗ[ℝ] ℝ).toAffineMap

@[simp, grind =] lemma switchLowerAff_apply (I : LowerSet P) (q : P)
    (K : SwitchLowerChain P I q) (u : {p : P // p ≠ q} → ℝ) :
    switchLowerAff P I q K u = ∑ p ∈ K.1, u p := rfl

/-- The upper affine functional associated with `r : SwitchUpperIndex P q`: constant `1` for
`none` and coordinate projection `u r.1` for `some r`. -/
def switchUpperAff (q : P) : SwitchUpperIndex P q → (({p : P // p ≠ q} → ℝ) →ᵃ[ℝ] ℝ)
  | none => AffineMap.const ℝ _ (1 : ℝ)
  | some r => AffineMap.proj r.1

@[simp, grind =] lemma switchUpperAff_none (q : P) (u : {p : P // p ≠ q} → ℝ) :
    switchUpperAff P q none u = 1 := rfl

@[simp, grind =] lemma switchUpperAff_some (q : P) (r : {r : {p : P // p ≠ q} // q < r.1})
    (u : {p : P // p ≠ q} → ℝ) :
    switchUpperAff P q (some r) u = u r.1 := rfl

variable [Finite P]

/-- The piecewise-affine convex lower bounding function
$L(u) = \max \{ \sum_{p \in K} u_p : K \subseteq I \text{ chain below } q \}$. -/
noncomputable def switchL (I : LowerSet P) (q : P) (u : {p : P // p ≠ q} → ℝ) : ℝ :=
  let _ : Fintype (SwitchLowerChain P I q) := Fintype.ofFinite _
  Convex.pwMax (switchLowerAff P I q) u

/-- The piecewise-affine concave upper bounding function
$U(u) = \min (\{ u_r : r > q \} \cup \{ 1 \})$. -/
noncomputable def switchU (q : P) (u : {p : P // p ≠ q} → ℝ) : ℝ :=
  let _ : Fintype (SwitchUpperIndex P q) := Fintype.ofFinite _
  Convex.pwMin (switchUpperAff P q) u

/-- Definitional characterization of `Order.switchL` as `Convex.pwMax`. -/
theorem switchL_def (I : LowerSet P) (q : P) (u : {p : P // p ≠ q} → ℝ) :
    switchL P I q u =
      @Convex.pwMax _ _ _ _ (Fintype.ofFinite _) _ (switchLowerAff P I q) u := rfl

/-- Definitional characterization of `Order.switchU` as `Convex.pwMin`. -/
theorem switchU_def (q : P) (u : {p : P // p ≠ q} → ℝ) :
    switchU P q u =
      @Convex.pwMin _ _ _ _ (Fintype.ofFinite _) _ (switchUpperAff P q) u := rfl

/-- Every chain sum `switchLowerAff P I q K u` is bounded above by `switchL P I q u`. -/
theorem switchLowerAff_le_switchL (I : LowerSet P) (q : P) (K : SwitchLowerChain P I q)
    (u : {p : P // p ≠ q} → ℝ) :
    switchLowerAff P I q K u ≤ switchL P I q u := by
  let _ : Fintype (SwitchLowerChain P I q) := Fintype.ofFinite _
  exact Convex.le_pwMax (switchLowerAff P I q) K u

/-- `switchL P I q u` is attained at some chain `K : SwitchLowerChain P I q`. -/
theorem exists_eq_switchL (I : LowerSet P) (q : P) (u : {p : P // p ≠ q} → ℝ) :
    ∃ K : SwitchLowerChain P I q, switchL P I q u = switchLowerAff P I q K u := by
  let _ : Fintype (SwitchLowerChain P I q) := Fintype.ofFinite _
  exact Convex.exists_eq_pwMax (switchLowerAff P I q) u

/-- `switchL P I q u ≤ c` holds iff every chain sum `switchLowerAff P I q K u ≤ c`. -/
theorem switchL_le_iff {I : LowerSet P} {q : P} {u : {p : P // p ≠ q} → ℝ} {c : ℝ} :
    switchL P I q u ≤ c ↔ ∀ K : SwitchLowerChain P I q, switchLowerAff P I q K u ≤ c := by
  refine ⟨fun h K ↦ (switchLowerAff_le_switchL P I q K u).trans h, fun h ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_eq_switchL P I q u
  exact hK ▸ h K

/-- `switchU P q u` is bounded above by every `switchUpperAff P q r u`. -/
theorem switchU_le_switchUpperAff (q : P) (r : SwitchUpperIndex P q)
    (u : {p : P // p ≠ q} → ℝ) :
    switchU P q u ≤ switchUpperAff P q r u := by
  let _ : Fintype (SwitchUpperIndex P q) := Fintype.ofFinite _
  exact Convex.pwMin_le (switchUpperAff P q) r u

/-- `switchU P q u` is attained at some index `r : SwitchUpperIndex P q`. -/
theorem exists_eq_switchU (q : P) (u : {p : P // p ≠ q} → ℝ) :
    ∃ r : SwitchUpperIndex P q, switchU P q u = switchUpperAff P q r u := by
  let _ : Fintype (SwitchUpperIndex P q) := Fintype.ofFinite _
  exact Convex.exists_eq_pwMin (switchUpperAff P q) u

/-- `c ≤ switchU P q u` holds iff `c ≤ switchUpperAff P q r u` for all `r`. -/
theorem le_switchU_iff {q : P} {u : {p : P // p ≠ q} → ℝ} {c : ℝ} :
    c ≤ switchU P q u ↔ ∀ r : SwitchUpperIndex P q, c ≤ switchUpperAff P q r u := by
  refine ⟨fun h r ↦ h.trans (switchU_le_switchUpperAff P q r u), fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_eq_switchU P q u
  exact hr ▸ h r

/-- The lower function `switchL` is nonnegative everywhere (via the empty chain). -/
theorem switchL_nonneg (I : LowerSet P) (q : P) (u : {p : P // p ≠ q} → ℝ) :
    0 ≤ switchL P I q u := by
  have h := switchLowerAff_le_switchL P I q
    ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩ u
  change ∑ p ∈ (∅ : Finset _), u p ≤ switchL P I q u at h
  rwa [Finset.sum_empty] at h

/-- The upper function `switchU` is at most `1` everywhere (via `none`). -/
theorem switchU_le_one (q : P) (u : {p : P // p ≠ q} → ℝ) :
    switchU P q u ≤ 1 := switchU_le_switchUpperAff P q none u

/-- On `Order.switchBase P I q`, whenever `q ∉ I`, we have `switchL P I q u ≤ switchU P q u`. -/
theorem switchL_le_switchU {I : LowerSet P} {q : P} (hq : q ∉ I)
    {u : {p : P // p ≠ q} → ℝ} (hu : u ∈ switchBase P I q) :
    switchL P I q u ≤ switchU P q u := by
  rw [switchL_le_iff]; intro K; rw [le_switchU_iff]; intro r
  cases r with
  | none => exact hu.2.2.2.2 K.1 (fun p hp ↦ (K.2.1 p hp).1) K.2.2
  | some r =>
    have hrI : r.1 ∉ switchBaseIdeal I q := fun hr ↦ hq (I.lower r.2.le hr)
    exact hu.2.2.2.1 r.1 hrI K.1 (fun p hp ↦ ⟨(K.2.1 p hp).1, (K.2.1 p hp).2.trans r.2⟩) K.2.2

/-- If no element of `I` lies strictly below `q`, then `switchL P I q u = 0` everywhere. -/
theorem switchL_eq_zero_of_forall_not_lt {I : LowerSet P} {q : P}
    (hnone : ∀ p ∈ I, ¬ p < q) (u : {p : P // p ≠ q} → ℝ) :
    switchL P I q u = 0 := by
  refine le_antisymm ?_ (switchL_nonneg P I q u)
  rw [switchL_le_iff]; intro K
  have hemp : K.1 = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦
    hnone p.1 (K.2.1 p hp).1 (K.2.1 p hp).2
  simp [hemp]

/-- If no element of `P` lies strictly above `q`, then `switchU P q u = 1` everywhere. -/
theorem switchU_eq_one_of_forall_not_gt {q : P}
    (hnone : ∀ r : P, ¬ q < r) (u : {p : P // p ≠ q} → ℝ) :
    switchU P q u = 1 := by
  refine le_antisymm (switchU_le_one P q u) ?_
  rw [le_switchU_iff]; intro r
  cases r with
  | none => exact le_rfl
  | some r => exact False.elim (hnone r.1.1 r.2)

end SwitchLU

/-! ### Fiber descriptions of $\mathcal{O}_I(P)$ and $\mathcal{O}_{I \cup \{q\}}(P)$ -/

section FiberHelpers

private lemma chain_lift_subtype {P : Type*} [PartialOrder P] {q : P}
    {K : Finset {p : P // p ≠ q}} (hK : IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})) :
    IsChain (· ≤ ·) ((K.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset P) : Set P) := by
  rintro a ha b hb hne
  rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
  exact hK ha' hb' fun h ↦ hne (congrArg Subtype.val h)

private def subtypeEmbedOfNotMem {P : Type*} {q : P} {K : Finset P} (hqK : q ∉ K) :
    {p : P // p ∈ K} ↪ {p : P // p ≠ q} where
  toFun x := ⟨x.1, fun h ↦ hqK (h ▸ x.2)⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

private lemma chain_preimage_subtype {P : Type*} [PartialOrder P] {q : P} {K : Finset P}
    (hqK : q ∉ K) (hK : IsChain (· ≤ ·) (K : Set P)) :
    IsChain (· ≤ ·) ((K.attach.map (subtypeEmbedOfNotMem hqK) :
        Finset {p : P // p ≠ q}) : Set {p : P // p ≠ q}) := by
  rintro a ha b hb hne
  rcases Finset.mem_map.mp ha with ⟨a', _, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨b', _, rfl⟩
  exact hK a'.2 b'.2 fun h ↦ hne (Subtype.ext h)

private lemma sum_preimage_subtype {P : Type*} [DecidableEq P] {q : P} {K : Finset P}
    (hqK : q ∉ K) (u : {p : P // p ≠ q} → ℝ) (z : ℝ) :
    ∑ p ∈ K, (switchCoordEquiv P q).symm (u, z) p =
      ∑ p ∈ K.attach.map (subtypeEmbedOfNotMem hqK), u p := by
  rw [Finset.sum_map, ← Finset.sum_attach K]
  exact Finset.sum_congr rfl fun x _ ↦
    switchCoordEquiv_symm_apply_of_ne P q (u, z) (fun h ↦ hqK (h ▸ x.2))

private lemma mem_image_switchCoordEquiv_iff {P : Type*} [DecidableEq P] {q : P} {S : Set (P → ℝ)}
    {u : {p : P // p ≠ q} → ℝ} {z : ℝ} :
    (u, z) ∈ switchCoordEquiv P q '' S ↔ (switchCoordEquiv P q).symm (u, z) ∈ S := by
  constructor
  · rintro ⟨x, hx, hEq⟩
    have : x = (switchCoordEquiv P q).symm (u, z) := by rw [← hEq, AffineEquiv.symm_apply_apply]
    exact this ▸ hx
  · intro hx; exact ⟨_, hx, AffineEquiv.apply_symm_apply _ _⟩

private lemma chain_erase_q_le_switchL {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P]
    {I : LowerSet P} {q : P} (hq : q ∉ I) {K : Finset P} (hqK : q ∈ K)
    (hKI : ∀ p ∈ K, p = q ∨ p ∈ I) (hK : IsChain (· ≤ ·) (K : Set P))
    (u : {p : P // p ≠ q} → ℝ) (z : ℝ) :
    ∑ p ∈ K, (switchCoordEquiv P q).symm (u, z) p ≤ z + switchL P I q u := by
  let K₀ := K.erase q
  have hqK₀ : q ∉ K₀ := Finset.notMem_erase q K
  have hK₀_chain : IsChain (· ≤ ·) (K₀ : Set P) := hK.mono (by simp [K₀])
  let K' : Finset {p : P // p ≠ q} := K₀.attach.map (subtypeEmbedOfNotMem hqK₀)
  have hK'_sub : ∀ p ∈ K', p.1 ∈ I ∧ p.1 < q := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩
    have hxK := Finset.mem_of_mem_erase x.2
    have hxq := Finset.ne_of_mem_erase x.2
    have hxI : x.1 ∈ I := (hKI x.1 hxK).resolve_left hxq
    have hltq : x.1 < q := (hK hxK hqK hxq).elim (fun hle ↦ lt_of_le_of_ne hle hxq)
      fun hge ↦ False.elim (hq (I.lower hge hxI))
    exact ⟨hxI, hltq⟩
  rw [← Finset.add_sum_erase K _ hqK, switchCoordEquiv_symm_apply_self,
    sum_preimage_subtype hqK₀ u z]
  have hL : ∑ p ∈ K', u p ≤ switchL P I q u := switchLowerAff_le_switchL P I q
    ⟨K', hK'_sub, chain_preimage_subtype hqK₀ hK₀_chain⟩ u
  change z + ∑ p ∈ K', u p ≤ z + switchL P I q u
  linarith

end FiberHelpers

section FiberDescription

variable (P : Type*) [PartialOrder P] [Finite P] [DecidableEq P]

/-- **Fiber description before the switch**: under `Order.switchCoordEquiv P q`, the chain-order
polytope $\mathcal{O}_I(P)$ is the region $\{(u, z) : u \in B,\; L(u) \le z \le U(u)\}$. -/
theorem image_switchCoordEquiv_chainOrderPolytope {I : LowerSet P} {q : P}
    (hq : q ∉ I ∧ ∀ p, p < q → p ∈ I) :
    switchCoordEquiv P q '' chainOrderPolytope P I =
      {p | p.1 ∈ switchBase P I q ∧ switchL P I q p.1 ≤ p.2 ∧ p.2 ≤ switchU P q p.1} := by
  ext ⟨u, z⟩
  rw [mem_image_switchCoordEquiv_iff]
  change (switchCoordEquiv P q).symm (u, z) ∈ chainOrderPolytope P I ↔
    u ∈ switchBase P I q ∧ switchL P I q u ≤ z ∧ z ≤ switchU P q u
  set v := (switchCoordEquiv P q).symm (u, z)
  have hvq : v q = z := switchCoordEquiv_symm_apply_self P q (u, z)
  have hvp : ∀ p : {p : P // p ≠ q}, v p.1 = u p := fun p ↦
    switchCoordEquiv_symm_apply_of_ne P q (u, z) p.2
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun p hp ↦ hvp p ▸ hv.1 p.1 hp, fun r hr ↦ hvp r ▸ hv.2.1 r.1 hr,
        fun r r' hr hr' hlt ↦ by rw [← hvp r, ← hvp r']; exact hv.2.2.1 r.1 r'.1 hr hr' hlt,
        fun r hr K hKI hK ↦ ?_, fun K hKI hK ↦ ?_⟩
      · simpa [Finset.sum_map, hvp] using hv.2.2.2.1 r.1 hr
          (K.map ⟨Subtype.val, Subtype.val_injective⟩)
          (fun p hp ↦ by rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩; exact hKI p' hp')
          (chain_lift_subtype hK)
      · simpa [Finset.sum_map, hvp] using hv.2.2.2.2
          (K.map ⟨Subtype.val, Subtype.val_injective⟩)
          (fun p hp ↦ by rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩; exact hKI p' hp')
          (chain_lift_subtype hK)
    · rw [switchL_le_iff]; intro K
      simpa [Finset.sum_map, hvp, hvq] using hv.2.2.2.1 q hq.1
        (K.1.map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun p hp ↦ by rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩; exact K.2.1 p' hp')
        (chain_lift_subtype K.2.2)
    · rw [le_switchU_iff]; intro r
      cases r with
      | none => exact hvq ▸ (hv.2.1 q hq.1).2
      | some r =>
        simpa [hvq, hvp] using hv.2.2.1 q r.1.1 hq.1 (fun hr ↦ hq.1 (I.lower r.2.le hr)) r.2
  · rintro ⟨hu, hLz, hzU⟩
    have hz0 : 0 ≤ z := (switchL_nonneg P I q u).trans hLz
    have hz1 : z ≤ 1 := hzU.trans (switchU_le_one P q u)
    refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_, fun r r' hr hr' hlt ↦ ?_,
      fun r hr K hKI hK ↦ ?_, fun K hKI hK ↦ ?_⟩
    · have hpq : p ≠ q := fun h ↦ hq.1 (h ▸ hp)
      rw [hvp ⟨p, hpq⟩]; exact hu.1 ⟨p, hpq⟩ hp
    · by_cases hrq : r = q
      · exact hrq ▸ hvq.symm ▸ ⟨hz0, hz1⟩
      · rw [hvp ⟨r, hrq⟩]; exact hu.2.1 ⟨r, hrq⟩ hr
    · by_cases hrq : r = q
      · subst hrq; have hr'q : r' ≠ r := hlt.ne'; rw [hvq, hvp ⟨r', hr'q⟩]
        exact hzU.trans (switchU_le_switchUpperAff P r (some ⟨⟨r', hr'q⟩, hlt⟩) u)
      · by_cases hr'q : r' = q
        · exact False.elim (hr (hq.2 r (hr'q ▸ hlt)))
        · rw [hvp ⟨r, hrq⟩, hvp ⟨r', hr'q⟩]; exact hu.2.2.1 ⟨r, hrq⟩ ⟨r', hr'q⟩ hr hr' hlt
    · have hqK : q ∉ K := fun hqK ↦ hq.1 (hKI q hqK).1
      rw [sum_preimage_subtype hqK u z]
      let K' : Finset {p : P // p ≠ q} := K.attach.map (subtypeEmbedOfNotMem hqK)
      have hK'_chain := chain_preimage_subtype hqK hK
      by_cases hrq : r = q
      · subst hrq; rw [hvq]
        refine (switchLowerAff_le_switchL P I r ⟨K', fun p hp ↦ ?_, hK'_chain⟩ u).trans hLz
        rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩; exact hKI x.1 x.2
      · rw [hvp ⟨r, hrq⟩]
        refine hu.2.2.2.1 ⟨r, hrq⟩ hr K' (fun p hp ↦ ?_) hK'_chain
        rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩; exact hKI x.1 x.2
    · have hqK : q ∉ K := fun hqK ↦ hq.1 (hKI q hqK)
      rw [sum_preimage_subtype hqK u z]
      refine hu.2.2.2.2 _ (fun p hp ↦ ?_) (chain_preimage_subtype hqK hK)
      rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩; exact hKI x.1 x.2

/-- **Fiber description after the switch**: under `Order.switchCoordEquiv P q`, the chain-order
polytope $\mathcal{O}_{I \cup \{q\}}(P)$ is the region
$\{(u, z) : u \in B,\; 0 \le z \le U(u) - L(u)\}$. -/
theorem image_switchCoordEquiv_chainOrderPolytope_insert {I : LowerSet P} {q : P}
    (hq : q ∉ I ∧ ∀ p, p < q → p ∈ I) :
    switchCoordEquiv P q '' chainOrderPolytope P (switchInsert I q hq.2) =
      {p | p.1 ∈ switchBase P I q ∧ 0 ≤ p.2 ∧ p.2 ≤ switchU P q p.1 - switchL P I q p.1} := by
  ext ⟨u, z⟩
  rw [mem_image_switchCoordEquiv_iff]
  change (switchCoordEquiv P q).symm (u, z) ∈ chainOrderPolytope P (switchInsert I q hq.2) ↔
    u ∈ switchBase P I q ∧ 0 ≤ z ∧ z ≤ switchU P q u - switchL P I q u
  set v := (switchCoordEquiv P q).symm (u, z)
  have hvq : v q = z := switchCoordEquiv_symm_apply_self P q (u, z)
  have hvp : ∀ p : {p : P // p ≠ q}, v p.1 = u p := fun p ↦
    switchCoordEquiv_symm_apply_of_ne P q (u, z) p.2
  have hnotI_of_ne : ∀ r : {p : P // p ≠ q},
      r.1 ∉ switchInsert I q hq.2 ↔ r.1 ∉ I := fun r ↦ by simp [mem_switchInsert_iff, r.2]
  constructor
  · intro hv
    refine ⟨?_, hvq ▸ hv.1 q (Or.inl rfl), ?_⟩
    · refine ⟨fun p hp ↦ hvp p ▸ hv.1 p.1 (Or.inr hp),
        fun r hr ↦ hvp r ▸ hv.2.1 r.1 ((hnotI_of_ne r).mpr hr),
        fun r r' hr hr' hlt ↦ by
          rw [← hvp r, ← hvp r']
          exact hv.2.2.1 r.1 r'.1 ((hnotI_of_ne r).mpr hr) ((hnotI_of_ne r').mpr hr') hlt,
        fun r hr K hKI hK ↦ ?_, fun K hKI hK ↦ ?_⟩
      · simpa [Finset.sum_map, hvp] using hv.2.2.2.1 r.1 ((hnotI_of_ne r).mpr hr)
          (K.map ⟨Subtype.val, Subtype.val_injective⟩)
          (fun p hp ↦ by
            rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
            exact ⟨Or.inr (hKI p' hp').1, (hKI p' hp').2⟩)
          (chain_lift_subtype hK)
      · simpa [Finset.sum_map, hvp] using hv.2.2.2.2
          (K.map ⟨Subtype.val, Subtype.val_injective⟩)
          (fun p hp ↦ by
            rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩; exact Or.inr (hKI p' hp'))
          (chain_lift_subtype hK)
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, switchL_le_iff]; intro K
      rw [le_sub_iff_add_le, le_switchU_iff]; intro r
      let Kq : Finset P := insert q (K.1.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hq_not_map : q ∉ K.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun x _ hx ↦ x.2 hx
      have hKq_chain : IsChain (· ≤ ·) (Kq : Set P) := by
        rw [Finset.coe_insert]
        refine (chain_lift_subtype K.2.2).insert fun p hp _ ↦ ?_
        rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩; exact Or.inr (K.2.1 p' hp').2.le
      have hKq_sum : ∑ p ∈ Kq, v p = z + switchLowerAff P I q K u := by
        simp [Kq, Finset.sum_insert hq_not_map, hvq, Finset.sum_map, hvp]
      cases r with
      | none =>
        have hsum := hv.2.2.2.2 Kq (fun p hp ↦ by
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact Or.inl rfl
          · rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩; exact Or.inr (K.2.1 p' hp').1)
          hKq_chain
        rw [hKq_sum] at hsum; simp only [switchUpperAff_none]; linarith
      | some r =>
        have hrI : r.1.1 ∉ switchInsert I q hq.2 := by
          rw [hnotI_of_ne r.1]; exact fun hr ↦ hq.1 (I.lower r.2.le hr)
        have hsum := hv.2.2.2.1 r.1.1 hrI Kq (fun p hp ↦ by
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact ⟨Or.inl rfl, r.2⟩
          · rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
            exact ⟨Or.inr (K.2.1 p' hp').1, (K.2.1 p' hp').2.trans r.2⟩)
          hKq_chain
        rw [hKq_sum, hvp] at hsum; simp only [switchUpperAff_some]; linarith
  · rintro ⟨hu, hz0, hzUL⟩
    refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_, fun r r' hr hr' hlt ↦ ?_,
      fun r hr K hKI hK ↦ ?_, fun K hKI hK ↦ ?_⟩
    · rcases hp with rfl | hpI
      · exact hvq.symm ▸ hz0
      · have hpq : p ≠ q := fun h ↦ hq.1 (h ▸ hpI)
        rw [hvp ⟨p, hpq⟩]; exact hu.1 ⟨p, hpq⟩ hpI
    · have hrq : r ≠ q := fun h ↦ hr (Or.inl h)
      rw [hvp ⟨r, hrq⟩]; exact hu.2.1 ⟨r, hrq⟩ fun h ↦ hr (Or.inr h)
    · have hrq : r ≠ q := fun h ↦ hr (Or.inl h)
      have hr'q : r' ≠ q := fun h ↦ hr' (Or.inl h)
      rw [hvp ⟨r, hrq⟩, hvp ⟨r', hr'q⟩]
      exact hu.2.2.1 ⟨r, hrq⟩ ⟨r', hr'q⟩ (fun h ↦ hr (Or.inr h)) (fun h ↦ hr' (Or.inr h)) hlt
    · have hrq : r ≠ q := fun h ↦ hr (Or.inl h)
      by_cases hqK : q ∈ K
      · have hle := chain_erase_q_le_switchL hq.1 hqK (fun p hp ↦ (hKI p hp).1) hK u z
        have hUle := switchU_le_switchUpperAff P q (some ⟨⟨r, hrq⟩, (hKI q hqK).2⟩) u
        simp only [switchUpperAff_some] at hUle
        rw [hvp ⟨r, hrq⟩]; linarith
      · rw [sum_preimage_subtype hqK u z, hvp ⟨r, hrq⟩]
        refine hu.2.2.2.1 ⟨r, hrq⟩ (fun h ↦ hr (Or.inr h)) _ (fun p hp ↦ ?_)
          (chain_preimage_subtype hqK hK)
        rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩
        exact ⟨(hKI x.1 x.2).1.resolve_left (fun h ↦ hqK (h ▸ x.2)), (hKI x.1 x.2).2⟩
    · by_cases hqK : q ∈ K
      · linarith [chain_erase_q_le_switchL hq.1 hqK hKI hK u z, switchU_le_one P q u]
      · rw [sum_preimage_subtype hqK u z]
        refine hu.2.2.2.2 _ (fun p hp ↦ ?_) (chain_preimage_subtype hqK hK)
        rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩
        exact (hKI x.1 x.2).resolve_left (fun h ↦ hqK (h ▸ x.2))

end FiberDescription

/-! ### Switch subdivisions $\mathcal{S}$, $\mathcal{T}$, and $\mathcal{R}$ -/

section SwitchSubdivisions

variable (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]

/-- The max-subdivision $\mathcal{S}$ of `Order.switchBase P I q` induced by `switchLowerAff`. -/
noncomputable def switchS (I : LowerSet P) (q : P) : Finset (Set ({p : P // p ≠ q} → ℝ)) :=
  Convex.maxSubdivision (switchBase P I q) (switchLowerAff P I q)

/-- The min-subdivision $\mathcal{T}$ of `Order.switchBase P I q` induced by `switchUpperAff`. -/
noncomputable def switchT (I : LowerSet P) (q : P) : Finset (Set ({p : P // p ≠ q} → ℝ)) :=
  Convex.minSubdivision (switchBase P I q) (switchUpperAff P q)

/-- The common refinement $\mathcal{R} = \mathcal{S} \vee \mathcal{T}$ on
`Order.switchBase P I q`. -/
noncomputable def switchR (I : LowerSet P) (q : P) : Finset (Set ({p : P // p ≠ q} → ℝ)) :=
  Convex.subdivisionRefinement (switchS P I q) (switchT P I q)

/-- Definitional characterization of `Order.switchS`. -/
theorem switchS_def (I : LowerSet P) (q : P) :
    switchS P I q = Convex.maxSubdivision (switchBase P I q) (switchLowerAff P I q) := rfl

/-- Definitional characterization of `Order.switchT`. -/
theorem switchT_def (I : LowerSet P) (q : P) :
    switchT P I q = Convex.minSubdivision (switchBase P I q) (switchUpperAff P q) := rfl

/-- Definitional characterization of `Order.switchR`. -/
theorem switchR_def (I : LowerSet P) (q : P) :
    switchR P I q = Convex.subdivisionRefinement (switchS P I q) (switchT P I q) := rfl

/-- `Order.switchS P I q` is a polyhedral subdivision of `Order.switchBase P I q`. -/
theorem isPolyhedralSubdivision_switchS (I : LowerSet P) (q : P) :
    Convex.IsPolyhedralSubdivision (switchBase P I q) (switchS P I q) :=
  Convex.isPolyhedralSubdivision_maxSubdivision (isPolytope_switchBase P I q)
    (switchLowerAff P I q)

/-- `Order.switchT P I q` is a polyhedral subdivision of `Order.switchBase P I q`. -/
theorem isPolyhedralSubdivision_switchT (I : LowerSet P) (q : P) :
    Convex.IsPolyhedralSubdivision (switchBase P I q) (switchT P I q) :=
  Convex.isPolyhedralSubdivision_minSubdivision (isPolytope_switchBase P I q)
    (switchUpperAff P q)

/-- `Order.switchR P I q` is a polyhedral subdivision of `Order.switchBase P I q`. -/
theorem isPolyhedralSubdivision_switchR (I : LowerSet P) (q : P) :
    Convex.IsPolyhedralSubdivision (switchBase P I q) (switchR P I q) :=
  (isPolyhedralSubdivision_switchS P I q).refinement (isPolyhedralSubdivision_switchT P I q)

/-- If no element of `I` lies strictly below `q`, then `Order.switchS P I q` is the trivial
subdivision consisting of all nonempty faces of `Order.switchBase P I q`. -/
theorem switchS_eq_nonemptyFacesFinset_of_forall_not_lt {I : LowerSet P} {q : P}
    (hnone : ∀ p ∈ I, ¬ p < q) :
    switchS P I q = (isPolytope_switchBase P I q).nonemptyFacesFinset := by
  let _ : Fintype (SwitchLowerChain P I q) := Fintype.ofFinite _
  exact Convex.maxSubdivision_eq_nonemptyFacesFinset_of_isAffineOn (isPolytope_switchBase P I q)
    (switchLowerAff P I q) ⟨AffineMap.const ℝ _ (0 : ℝ), fun u _ ↦
      switchL_eq_zero_of_forall_not_lt P hnone u⟩

/-- If no element of `P` lies strictly above `q`, then `Order.switchT P I q` is the trivial
subdivision consisting of all nonempty faces of `Order.switchBase P I q`. -/
theorem switchT_eq_nonemptyFacesFinset_of_forall_not_gt (I : LowerSet P) {q : P}
    (hnone : ∀ r : P, ¬ q < r) :
    switchT P I q = (isPolytope_switchBase P I q).nonemptyFacesFinset := by
  let _ : Fintype (SwitchUpperIndex P q) := Fintype.ofFinite _
  exact Convex.minSubdivision_eq_nonemptyFacesFinset_of_isAffineOn (isPolytope_switchBase P I q)
    (switchUpperAff P q) ⟨AffineMap.const ℝ _ (1 : ℝ), fun u _ ↦
      switchU_eq_one_of_forall_not_gt P hnone u⟩

end SwitchSubdivisions

/-! ### Transversality of $\mathcal{S}$ and $\mathcal{T}$ relative to faces of $B$ -/

section Transversality

private lemma continuous_pwMax {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι] (ℓ : ι → (E →ᵃ[ℝ] ℝ)) :
    Continuous (Convex.pwMax ℓ) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    (ℓ i).continuous_of_finiteDimensional

private lemma eq_zero_on_of_concaveOn_of_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Set E} {g : E → ℝ}
    (hg_conc : ConcaveOn ℝ F g) (hg_nn : ∀ x ∈ F, 0 ≤ g x)
    {u : E} (hu : u ∈ intrinsicInterior ℝ F) (hgu : g u = 0) :
    ∀ x ∈ F, g x = 0 := by
  intro x hxF
  have huF := intrinsicInterior_subset hu
  obtain ⟨uA, huA_int, huA_eq⟩ := mem_intrinsicInterior.mp hu
  let φ : ℝ → affineSpan ℝ F := fun t ↦ ⟨u + t • (u - x), by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (direction_affineSpan ℝ F ▸ vsub_mem_vectorSpan ℝ huF hxF))
      (huA_eq ▸ uA.2)⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _ : Continuous φ)
      |>.continuousAt.preimage_mem_nhds
        ((Subtype.ext (by simp [φ, huA_eq]) : φ 0 = uA) ▸ isOpen_interior.mem_nhds huA_int)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hyF : u + t • (u - x) ∈ F :=
    interior_subset (s := (Subtype.val ⁻¹' F : Set (affineSpan ℝ F)))
      (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
                  exact half_lt_self hδ_pos))
  have h1t_pos : 0 < 1 + t := by linarith
  have ha : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr h1t_pos.le
  have hle := hg_conc.2 hyF hxF ha (mul_nonneg ht_pos.le ha) (by field_simp)
  have hcomb : (1 + t)⁻¹ • (u + t • (u - x)) + (t * (1 + t)⁻¹) • x = u := by
    simp only [smul_add, smul_sub, smul_smul]
    rw [← add_sub_assoc, ← add_smul, show (1 + t)⁻¹ + (1 + t)⁻¹ * t = 1 by field_simp,
      one_smul, mul_comm (1 + t)⁻¹ t, sub_add_cancel]
  rw [hcomb, hgu] at hle; simp only [smul_eq_mul] at hle
  have htb_pos : 0 < t * (1 + t)⁻¹ := mul_pos ht_pos (inv_pos.mpr h1t_pos)
  have hterm1 : 0 ≤ (1 + t)⁻¹ * g (u + t • (u - x)) := mul_nonneg ha (hg_nn _ hyF)
  nlinarith [hg_nn x hxF]

private lemma sum_split_pos_neg {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (w : ι → ℝ)
    (g : ι → M) (hg0 : ∀ i ∈ s, w i = 0 → g i = 0) :
    ∑ i ∈ s, g i =
      (∑ i ∈ s.filter (fun i ↦ 0 < w i), g i) + (∑ i ∈ s.filter (fun i ↦ w i < 0), g i) := by
  classical
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2)]
  refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) fun i hiS hiU ↦ ?_).symm
  simp only [Finset.mem_union, Finset.mem_filter, hiS, true_and, not_or, not_lt] at hiU
  exact hg0 i hiS (by linarith)

private lemma signed_sum_eq_zero_of_convexOn_concaveOn {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Set E} {f : E → ℝ} (hconv : ConvexOn ℝ F f) (hconc : ConcaveOn ℝ F f)
    (s : Finset ι) (w : ι → ℝ) (p : ι → E) (hp : ∀ i ∈ s, p i ∈ F)
    (hw0 : ∑ i ∈ s, w i = 0) (hsum0 : ∑ i ∈ s, w i • p i = 0) :
    ∑ i ∈ s, w i * f (p i) = 0 := by
  classical
  let posS := s.filter fun i ↦ 0 < w i
  let negS := s.filter fun i ↦ w i < 0
  have hpos_neg : ∑ i ∈ posS, w i = ∑ i ∈ negS, (-w i) := by
    have hwsplit := sum_split_pos_neg s w w fun _ _ h ↦ h
    rw [Finset.sum_neg_distrib]; linarith
  set W := ∑ i ∈ posS, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2.le
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have hp0 : ∀ j ∈ posS, w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ (Finset.mem_filter.mp hj).2.le).mp hW0.symm
    have hn0 : ∀ j ∈ negS, -w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le).mp (hpos_neg.symm.trans hW0.symm)
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases lt_trichotomy (w i) 0 with hlt | heq | hgt
    · have := hn0 i (Finset.mem_filter.mpr ⟨hi, hlt⟩); rw [show w i = 0 by linarith, zero_mul]
    · rw [heq, zero_mul]
    · rw [hp0 i (Finset.mem_filter.mpr ⟨hi, hgt⟩), zero_mul]
  · have hsum_f (t : Finset ι) (c : ι → ℝ) (hpt : ∀ i ∈ t, p i ∈ F) (hc : ∀ i ∈ t, 0 ≤ c i)
        (hcsum : ∑ i ∈ t, c i = 1) : f (∑ i ∈ t, c i • p i) = ∑ i ∈ t, c i * f (p i) :=
      le_antisymm (hconv.map_sum_le hc hcsum hpt) (hconc.le_map_sum hc hcsum hpt)
    have hpt_eq : ∑ i ∈ posS, (w i / W) • p i = ∑ i ∈ negS, (-w i / W) • p i := by
      rw [← sub_eq_zero]
      have hs0 := sum_split_pos_neg s w (fun i ↦ w i • p i) fun i _ h ↦ by rw [h, zero_smul]
      have h1 : (∑ i ∈ posS, (w i / W) • p i) - (∑ i ∈ negS, (-w i / W) • p i) =
          W⁻¹ • ∑ i ∈ s, w i • p i := by
        rw [hs0, smul_add, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, div_eq_inv_mul]
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← neg_smul]; congr 1; ring
      rw [h1, hsum0, smul_zero]
    have hval_eq :=
      (hsum_f posS (fun i ↦ w i / W) (fun i hi ↦ hp i (Finset.mem_filter.mp hi).1)
        (fun i hi ↦ div_nonneg (Finset.mem_filter.mp hi).2.le hW_pos.le)
        (by rw [← Finset.sum_div, div_self hW_pos.ne'])).symm.trans
      (hpt_eq ▸ hsum_f negS (fun i ↦ -w i / W) (fun i hi ↦ hp i (Finset.mem_filter.mp hi).1)
        (fun i hi ↦ div_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le) hW_pos.le)
        (by rw [← Finset.sum_div, ← hpos_neg, div_self hW_pos.ne']))
    rw [sum_split_pos_neg s w (fun i ↦ w i * f (p i)) fun i _ h ↦ by rw [h, zero_mul]]
    have hmul := congrArg (W * ·) hval_eq
    rw [Finset.mul_sum, Finset.mul_sum] at hmul
    have hL : ∑ i ∈ posS, W * (w i / W * f (p i)) = ∑ i ∈ posS, w i * f (p i) :=
      Finset.sum_congr rfl fun i _ ↦ by field_simp
    have hR : ∑ i ∈ negS, W * (-w i / W * f (p i)) = -(∑ i ∈ negS, w i * f (p i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    rw [hL, hR] at hmul; linarith

private lemma isAffineOn_of_convexOn_and_concaveOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Set E} {f : E → ℝ}
    (hFne : F.Nonempty) (hconv : ConvexOn ℝ F f) (hconc : ConcaveOn ℝ F f) :
    Convex.IsAffineOn f F := by
  classical
  obtain ⟨x₀, hx₀F⟩ := hFne
  set V := vectorSpan ℝ F
  let S : Set V := {v : V | ∃ x ∈ F, v.1 = x - x₀}
  have hSspan : ⊤ ≤ Submodule.span ℝ S := by
    intro v _
    have hv : v.1 ∈ Submodule.span ℝ (V.subtype '' S) := by
      have h1 : vectorSpan ℝ F ≤ Submodule.span ℝ (V.subtype '' S) := by
        rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hxF, y, hyF, rfl⟩
        change x - y ∈ Submodule.span ℝ (V.subtype '' S)
        rw [show x - y = (x - x₀) - (y - x₀) by abel]
        exact Submodule.sub_mem _
          (Submodule.subset_span ⟨⟨x - x₀, vsub_mem_vectorSpan ℝ hxF hx₀F⟩, ⟨x, hxF, rfl⟩, rfl⟩)
          (Submodule.subset_span ⟨⟨y - x₀, vsub_mem_vectorSpan ℝ hyF hx₀F⟩, ⟨y, hyF, rfl⟩, rfl⟩)
      exact h1 v.2
    rw [← Submodule.map_span] at hv
    obtain ⟨w, hw, hweq⟩ := hv
    exact (Subtype.ext hweq : w = v) ▸ hw
  let b := Module.Basis.ofSpan hSspan
  choose pb hpbF hpb_eq using fun i ↦ Module.Basis.ofSpan_subset hSspan ⟨i, rfl⟩
  let φV : V →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦ f (pb i) - f x₀
  obtain ⟨L, hL⟩ := LinearMap.exists_extend φV
  refine ⟨L.toAffineMap + AffineMap.const ℝ E (f x₀ - L x₀), fun x hxF ↦ ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply]
  let v : V := ⟨x - x₀, vsub_mem_vectorSpan ℝ hxF hx₀F⟩
  have hLv : L x - L x₀ = φV v := by simpa [v, map_sub] using LinearMap.congr_fun hL v
  let supp := (b.repr v).support
  have hrepr : ∑ i ∈ supp, b.repr v i • b i = v := by
    simpa [supp, Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
  have hsum_v : ∑ i ∈ supp, (b.repr v i) • (pb i - x₀) = x - x₀ := by
    have h1 : V.subtype (∑ i ∈ supp, b.repr v i • b i) = x - x₀ := by
      rw [hrepr]; rfl
    rw [map_sum] at h1
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul]; exact congrArg _ (hpb_eq i).symm).trans h1
  have hφv : φV v = ∑ i ∈ supp, (b.repr v i) * (f (pb i) - f x₀) := by
    have h1 := congrArg φV hrepr.symm
    rw [map_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, Module.Basis.constr_basis])
  let idx := Option (Option {i // i ∈ supp})
  let w : idx → ℝ
    | none => 1 - ∑ i ∈ supp, b.repr v i
    | some none => -1
    | some (some i) => b.repr v i.1
  let p : idx → E
    | none => x₀
    | some none => x
    | some (some i) => pb i.1
  let sIdx : Finset idx := Finset.univ
  have hsum_w : ∑ k ∈ sIdx, w k = 0 := by
    change ∑ k : idx, w k = 0
    rw [Fintype.sum_option, Fintype.sum_option]
    have hsub : ∑ i : {i // i ∈ supp}, w (some (some i)) = ∑ i ∈ supp, b.repr v i :=
      Finset.sum_coe_sort supp (fun i ↦ b.repr v i)
    dsimp [w] at hsub ⊢; rw [hsub]; ring
  have hsum_p : ∑ k ∈ sIdx, w k • p k = 0 := by
    change ∑ k : idx, w k • p k = 0
    rw [Fintype.sum_option, Fintype.sum_option]
    have hsub : ∑ i : {i // i ∈ supp}, w (some (some i)) • p (some (some i)) =
        ∑ i ∈ supp, b.repr v i • pb i := Finset.sum_coe_sort supp (fun i ↦ b.repr v i • pb i)
    dsimp [w, p] at hsub ⊢; rw [hsub, sub_smul, one_smul, neg_one_smul]
    have hrearr : ∑ i ∈ supp, b.repr v i • pb i - (∑ i ∈ supp, b.repr v i) • x₀ =
        ∑ i ∈ supp, b.repr v i • (pb i - x₀) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    calc
      x₀ - (∑ i ∈ supp, b.repr v i) • x₀ + (-x + ∑ i ∈ supp, b.repr v i • pb i)
          = (∑ i ∈ supp, b.repr v i • pb i - (∑ i ∈ supp, b.repr v i) • x₀) - (x - x₀) := by abel
      _ = 0 := by rw [hrearr, hsum_v, sub_self]
  have hsum_f0 : ∑ k ∈ sIdx, w k * f (p k) = 0 :=
    signed_sum_eq_zero_of_convexOn_concaveOn hconv hconc sIdx w p (fun k _ ↦ by
      cases k with
      | none => exact hx₀F
      | some k' => cases k' with | none => exact hxF | some i => exact hpbF i.1) hsum_w hsum_p
  change ∑ k : idx, w k * f (p k) = 0 at hsum_f0
  rw [Fintype.sum_option, Fintype.sum_option] at hsum_f0
  have hsub_f : ∑ i : {i // i ∈ supp}, w (some (some i)) * f (p (some (some i))) =
      ∑ i ∈ supp, b.repr v i * f (pb i) :=
    Finset.sum_coe_sort supp (fun i ↦ b.repr v i * f (pb i))
  dsimp [w, p] at hsub_f hsum_f0; rw [hsub_f] at hsum_f0
  have hφ_expand : φV v = (∑ i ∈ supp, b.repr v i * f (pb i)) -
      (∑ i ∈ supp, b.repr v i) * f x₀ := by
    rw [hφv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-! #### Fourier's splitting of points in $B = \mathcal{O}_I(P \setminus \{q\})$ -/

section FourierSplit

variable {P : Type*} [PartialOrder P] [Finite P]

private lemma exists_max_of_chain_sub {Q : Type*} [PartialOrder Q] {K : Finset Q}
    (hK : IsChain (· ≤ ·) (K : Set Q)) (hKne : K.Nonempty) :
    ∃ m ∈ K, ∀ s ∈ K, s ≤ m := by
  obtain ⟨m, hmK, hmmax⟩ := K.exists_maximal hKne
  exact ⟨m, hmK, fun s hs ↦ by
    by_cases hsm : s = m
    · exact hsm ▸ le_rfl
    · exact (hK hs hmK hsm).elim id (hmmax hs)⟩

private noncomputable def chainPrefixMax (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) (p : {p : P // p ≠ q}) : ℝ :=
  sSup ((fun K : Finset {p : P // p ≠ q} ↦ ∑ s ∈ K, u s) ''
    {K | (∀ s ∈ K, s.1 ∈ I ∧ s ≤ p) ∧ IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})})

private noncomputable def chainStrictPrefixMax (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) (p : {p : P // p ≠ q}) : ℝ :=
  sSup ((fun K : Finset {p : P // p ≠ q} ↦ ∑ s ∈ K, u s) ''
    {K | (∀ s ∈ K, s.1 ∈ I ∧ s < p) ∧ IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})})

private lemma csSup_mem_of_finite_real {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  let m := hfin.toFinset.max' hne'
  have hm : m ∈ s := hfin.mem_toFinset.mp (Finset.max'_mem _ hne')
  exact (le_antisymm
    (csSup_le hne fun y hy ↦ Finset.le_max' _ y (hfin.mem_toFinset.mpr hy))
    (le_csSup hfin.bddAbove hm)) ▸ hm

private lemma exists_eq_chainPrefixMax (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) (p : {p : P // p ≠ q}) :
    ∃ K : Finset {p : P // p ≠ q}, (∀ s ∈ K, s.1 ∈ I ∧ s ≤ p) ∧
      IsChain (· ≤ ·) (K : Set {p : P // p ≠ q}) ∧
      chainPrefixMax I q u p = ∑ s ∈ K, u s := by
  have hmem := csSup_mem_of_finite_real
    ((Set.toFinite {K : Finset {p : P // p ≠ q} |
      (∀ s ∈ K, s.1 ∈ I ∧ s ≤ p) ∧ IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})}).image
      fun K ↦ ∑ s ∈ K, u s)
    ⟨0, ∅, ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩, by simp⟩
  rcases hmem with ⟨K, ⟨hKsub, hKchain⟩, hsum⟩
  exact ⟨K, hKsub, hKchain, hsum.symm⟩

private lemma exists_eq_chainStrictPrefixMax (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) (p : {p : P // p ≠ q}) :
    ∃ K : Finset {p : P // p ≠ q}, (∀ s ∈ K, s.1 ∈ I ∧ s < p) ∧
      IsChain (· ≤ ·) (K : Set {p : P // p ≠ q}) ∧
      chainStrictPrefixMax I q u p = ∑ s ∈ K, u s := by
  have hmem := csSup_mem_of_finite_real
    ((Set.toFinite {K : Finset {p : P // p ≠ q} |
      (∀ s ∈ K, s.1 ∈ I ∧ s < p) ∧ IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})}).image
      fun K ↦ ∑ s ∈ K, u s)
    ⟨0, ∅, ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩, by simp⟩
  rcases hmem with ⟨K, ⟨hKsub, hKchain⟩, hsum⟩
  exact ⟨K, hKsub, hKchain, hsum.symm⟩

private lemma sum_le_chainPrefixMax (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) {p : {p : P // p ≠ q}} {K : Finset {p : P // p ≠ q}}
    (hKsub : ∀ s ∈ K, s.1 ∈ I ∧ s ≤ p) (hKchain : IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})) :
    ∑ s ∈ K, u s ≤ chainPrefixMax I q u p :=
  le_csSup ((Set.toFinite _).image _).bddAbove ⟨K, ⟨hKsub, hKchain⟩, rfl⟩

private lemma sum_le_chainStrictPrefixMax (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) {p : {p : P // p ≠ q}} {K : Finset {p : P // p ≠ q}}
    (hKsub : ∀ s ∈ K, s.1 ∈ I ∧ s < p) (hKchain : IsChain (· ≤ ·) (K : Set {p : P // p ≠ q})) :
    ∑ s ∈ K, u s ≤ chainStrictPrefixMax I q u p :=
  le_csSup ((Set.toFinite _).image _).bddAbove ⟨K, ⟨hKsub, hKchain⟩, rfl⟩

private lemma chainPrefixMax_eq_strict_add {I : LowerSet P} {q : P}
    {u : {p : P // p ≠ q} → ℝ} (hu : u ∈ switchBase P I q)
    {p : {p : P // p ≠ q}} (hpI : p.1 ∈ I) :
    chainPrefixMax I q u p = chainStrictPrefixMax I q u p + u p := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hKsub, hKchain, hKeq⟩ := exists_eq_chainPrefixMax I q u p
    rw [hKeq]
    let K' := K.erase p
    have hK'sub : ∀ s ∈ K', s.1 ∈ I ∧ s < p := fun s hs ↦
      ⟨(hKsub s (Finset.mem_of_mem_erase hs)).1,
        lt_of_le_of_ne (hKsub s (Finset.mem_of_mem_erase hs)).2 (Finset.ne_of_mem_erase hs)⟩
    have hle' := sum_le_chainStrictPrefixMax I q u hK'sub (hKchain.mono (by simp [K']))
    by_cases hpK : p ∈ K
    · rw [← Finset.add_sum_erase K u hpK]; linarith
    · rw [show K' = K from Finset.erase_eq_of_notMem hpK] at hle'; linarith [hu.1 p hpI]
  · obtain ⟨K, hKsub, hKchain, hKeq⟩ := exists_eq_chainStrictPrefixMax I q u p
    have hpK : p ∉ K := fun hp ↦ (hKsub p hp).2.ne rfl
    have hK'sub : ∀ s ∈ insert p K, s.1 ∈ I ∧ s ≤ p := fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hsK
      · exact ⟨hpI, le_rfl⟩
      · exact ⟨(hKsub s hsK).1, (hKsub s hsK).2.le⟩
    have hK'chain : IsChain (· ≤ ·) (↑(insert p K) : Set {p : P // p ≠ q}) := by
      rw [Finset.coe_insert]; exact hKchain.insert fun s hs _ ↦ Or.inr (hKsub s hs).2.le
    have hle := sum_le_chainPrefixMax I q u hK'sub hK'chain
    rw [Finset.sum_insert hpK] at hle; linarith

private lemma chainStrictPrefixMax_nonneg (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) (p : {p : P // p ≠ q}) :
    0 ≤ chainStrictPrefixMax I q u p := by
  simpa using sum_le_chainStrictPrefixMax I q u (p := p) (K := ∅)
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) (by simp)

private lemma chainPrefixMax_le_strict_of_lt (I : LowerSet P) (q : P)
    (u : {p : P // p ≠ q} → ℝ) {p₁ p₂ : {p : P // p ≠ q}} (hlt : p₁ < p₂) :
    chainPrefixMax I q u p₁ ≤ chainStrictPrefixMax I q u p₂ := by
  obtain ⟨K, hKsub, hKchain, hKeq⟩ := exists_eq_chainPrefixMax I q u p₁
  rw [hKeq]
  exact sum_le_chainStrictPrefixMax I q u
    (fun s hs ↦ ⟨(hKsub s hs).1, (hKsub s hs).2.trans_lt hlt⟩) hKchain

private noncomputable def splitBy (I : LowerSet P) (q : P) (f : ℝ → ℝ)
    (u : {p : P // p ≠ q} → ℝ) (p : {p : P // p ≠ q}) : ℝ := by
  classical
  exact if p.1 ∈ I then f (chainPrefixMax I q u p) - f (chainStrictPrefixMax I q u p) else f (u p)

private noncomputable abbrev splitMinus (I : LowerSet P) (q : P) (θ : ℝ) :=
  splitBy I q (min · θ)

private noncomputable abbrev splitPlus (I : LowerSet P) (q : P) (θ : ℝ) :=
  splitBy I q (fun a ↦ max (a - θ) 0)

private lemma min_add_max_sub (a θ : ℝ) : min a θ + max (a - θ) 0 = a := by
  rcases le_total a θ with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

private lemma splitMinus_add_splitPlus {I : LowerSet P} {q : P} (θ : ℝ)
    {u : {p : P // p ≠ q} → ℝ} (hu : u ∈ switchBase P I q) :
    splitMinus I q θ u + splitPlus I q θ u = u := by
  classical
  funext p; simp only [Pi.add_apply, splitBy]
  by_cases hp : p.1 ∈ I
  · simp only [hp, ↓reduceIte]
    linarith [min_add_max_sub (chainPrefixMax I q u p) θ,
      min_add_max_sub (chainStrictPrefixMax I q u p) θ, chainPrefixMax_eq_strict_add hu hp]
  · simp only [hp, ↓reduceIte]; exact min_add_max_sub (u p) θ

private lemma sum_chain_telescope {I : LowerSet P} {q : P} {u : {p : P // p ≠ q} → ℝ}
    {f : ℝ → ℝ} (hf : Monotone f) (hf0 : 0 ≤ f 0) {K : Finset {p : P // p ≠ q}}
    (hKI : ∀ p ∈ K, p.1 ∈ I) (hKchain : IsChain (· ≤ ·) (K : Set {p : P // p ≠ q}))
    {m : {p : P // p ≠ q}} (hKm : ∀ p ∈ K, p ≤ m) :
    ∑ p ∈ K, (f (chainPrefixMax I q u p) - f (chainStrictPrefixMax I q u p)) ≤
      f (chainPrefixMax I q u m) := by
  classical
  induction hcard : K.card generalizing K m with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    refine hf0.trans (hf ?_)
    simpa using sum_le_chainPrefixMax I q u (p := m) (K := ∅) (by simp) (by simp)
  | succ n ih =>
    obtain ⟨pmax, hpmaxK, hK_le⟩ := exists_max_of_chain_sub hKchain (Finset.card_pos.mp (by omega))
    rw [← Finset.add_sum_erase K _ hpmaxK]
    have hM_mono : chainPrefixMax I q u pmax ≤ chainPrefixMax I q u m := by
      obtain ⟨L, hLsub, hLchain, hLeq⟩ := exists_eq_chainPrefixMax I q u pmax
      exact hLeq ▸ sum_le_chainPrefixMax I q u
        (fun s hs ↦ ⟨(hLsub s hs).1, (hLsub s hs).2.trans (hKm pmax hpmaxK)⟩) hLchain
    have herase_chain : IsChain (· ≤ ·) ((K.erase pmax : Finset _) : Set _) :=
      hKchain.mono (by simp)
    rcases (K.erase pmax).eq_empty_or_nonempty with hemp | hne'
    · rw [hemp, Finset.sum_empty, add_zero]
      linarith [hf0.trans (hf (chainStrictPrefixMax_nonneg I q u pmax)), hf hM_mono]
    · obtain ⟨p₂, hp₂E, hE_le⟩ := exists_max_of_chain_sub herase_chain hne'
      have hp₂_lt : p₂ < pmax :=
        lt_of_le_of_ne (hK_le p₂ (Finset.mem_of_mem_erase hp₂E)) (Finset.ne_of_mem_erase hp₂E)
      have hih := ih (fun s hs ↦ hKI s (Finset.mem_of_mem_erase hs)) herase_chain hE_le
        (by rw [Finset.card_erase_of_mem hpmaxK, hcard]; omega)
      linarith [hf (chainPrefixMax_le_strict_of_lt I q u hp₂_lt), hf hM_mono]

private lemma inv_smul_splitBy_mem {I : LowerSet P} {q : P} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : Monotone f) (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ c)
    {u : {p : P // p ≠ q} → ℝ} (hu : u ∈ switchBase P I q) :
    c⁻¹ • splitBy I q f u ∈ switchBase P I q := by
  classical
  have hcinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_, fun r r' hr hr' hlt ↦ ?_,
    fun r hr K hKI hKchain ↦ ?_, fun K hKI hKchain ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, splitBy, show p.1 ∈ I from hp, ↓reduceIte]
    refine mul_nonneg hcinv (sub_nonneg.mpr (hf ?_))
    rw [chainPrefixMax_eq_strict_add hu hp]; linarith [hu.1 p hp]
  · simp only [Pi.smul_apply, smul_eq_mul, splitBy, show r.1 ∉ I from hr, ↓reduceIte]
    exact ⟨mul_nonneg hcinv (hf0.trans (hf (hu.2.1 r hr).1)),
      (mul_le_mul_of_nonneg_left ((hf (hu.2.1 r hr).2).trans hf1) hcinv).trans_eq
        (inv_mul_cancel₀ hc.ne')⟩
  · simp only [Pi.smul_apply, smul_eq_mul, splitBy, show r.1 ∉ I from hr,
      show r'.1 ∉ I from hr', ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hf (hu.2.2.1 r r' hr hr' hlt)) hcinv
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hcinv
    have hr_val : splitBy I q f u r = f (u r) := by simp [splitBy, show r.1 ∉ I from hr]
    rw [hr_val]
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [Finset.sum_empty]; exact hf0.trans (hf (hu.2.1 r hr).1)
    · obtain ⟨m, hmK, hK_le⟩ := exists_max_of_chain_sub hKchain hKne
      have hsum_eq : ∑ p ∈ K, splitBy I q f u p =
          ∑ p ∈ K, (f (chainPrefixMax I q u p) - f (chainStrictPrefixMax I q u p)) :=
        Finset.sum_congr rfl fun p hp ↦ by simp [splitBy, show p.1 ∈ I from (hKI p hp).1]
      rw [hsum_eq]
      obtain ⟨L, hLsub, hLchain, hLeq⟩ := exists_eq_chainPrefixMax I q u m
      refine (sum_chain_telescope (u := u) hf hf0 (fun p hp ↦ (hKI p hp).1) hKchain hK_le).trans
        (hf (hLeq ▸ hu.2.2.2.1 r hr L
          (fun s hs ↦ ⟨(hLsub s hs).1, (hLsub s hs).2.trans_lt (hKI m hmK).2⟩) hLchain))
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨m, _, hK_le⟩ := exists_max_of_chain_sub hKchain hKne
      have hsum_eq : ∑ p ∈ K, splitBy I q f u p =
          ∑ p ∈ K, (f (chainPrefixMax I q u p) - f (chainStrictPrefixMax I q u p)) :=
        Finset.sum_congr rfl fun p hp ↦ by simp [splitBy, show p.1 ∈ I from hKI p hp]
      rw [hsum_eq]
      obtain ⟨L, hLsub, hLchain, hLeq⟩ := exists_eq_chainPrefixMax I q u m
      have hM1 : f (chainPrefixMax I q u m) ≤ c :=
        (hf (hLeq ▸ hu.2.2.2.2 L (fun s hs ↦ (hLsub s hs).1) hLchain)).trans hf1
      exact (mul_le_mul_of_nonneg_left
        ((sum_chain_telescope (u := u) hf hf0 hKI hKchain hK_le).trans hM1) hcinv).trans_eq
        (inv_mul_cancel₀ hc.ne')

private lemma inv_smul_splitMinus_mem {I : LowerSet P} {q : P} {θ : ℝ}
    (hθ0 : 0 < θ) {u : {p : P // p ≠ q} → ℝ} (hu : u ∈ switchBase P I q) :
    θ⁻¹ • splitMinus I q θ u ∈ switchBase P I q :=
  inv_smul_splitBy_mem hθ0 (fun _ _ h ↦ min_le_min_right θ h) (le_min le_rfl hθ0.le)
    (min_le_right 1 θ) hu

private lemma inv_smul_splitPlus_mem {I : LowerSet P} {q : P} {θ : ℝ}
    (hθ1 : θ < 1) {u : {p : P // p ≠ q} → ℝ} (hu : u ∈ switchBase P I q) :
    (1 - θ)⁻¹ • splitPlus I q θ u ∈ switchBase P I q :=
  inv_smul_splitBy_mem (sub_pos.mpr hθ1) (fun _ _ h ↦ max_le_max_right 0 (sub_le_sub_right h θ))
    (le_max_right _ _) (max_le le_rfl (sub_pos.mpr hθ1).le) hu

private lemma splitPlus_eq_zero_of_lt_q {I : LowerSet P} {q : P} {θ : ℝ}
    {u : {p : P // p ≠ q} → ℝ} (hu : u ∈ switchBase P I q) (hL : switchL P I q u < θ)
    {p : {p : P // p ≠ q}} (hpI : p.1 ∈ I) (hpq : p.1 < q) :
    splitPlus I q θ u p = 0 := by
  classical
  simp only [splitBy, hpI, ↓reduceIte]
  obtain ⟨L, hLsub, hLchain, hLeq⟩ := exists_eq_chainPrefixMax I q u p
  have hM_le : chainPrefixMax I q u p ≤ switchL P I q u := hLeq ▸
    switchLowerAff_le_switchL P I q
      ⟨L, fun s hs ↦ ⟨(hLsub s hs).1, lt_of_le_of_lt (hLsub s hs).2 hpq⟩, hLchain⟩ u
  have hm_le : chainStrictPrefixMax I q u p ≤ chainPrefixMax I q u p := by
    rw [chainPrefixMax_eq_strict_add hu hpI]; linarith [hu.1 p hpI]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

private lemma splitMinus_eq_theta_of_gt_q {I : LowerSet P} {q : P} (hq : q ∉ I) {θ : ℝ}
    {u : {p : P // p ≠ q} → ℝ} (hU : θ < switchU P q u)
    {r : {p : P // p ≠ q}} (hqr : q < r.1) :
    splitMinus I q θ u r = θ := by
  classical
  have hrI : r.1 ∉ I := fun hr ↦ hq (I.lower hqr.le hr)
  simp only [splitBy, hrI, ↓reduceIte]
  exact min_eq_right (hU.le.trans (switchU_le_switchUpperAff P q (some ⟨r, hqr⟩) u))

end FourierSplit

/-! #### Tangent-space containment and main transversality theorem -/

private lemma mem_vectorSpan_of_eventually_mem_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {u v : E} (huC : u ∈ C)
    (h : ∃ t > (0 : ℝ), u + t • v ∈ C) :
    v ∈ vectorSpan ℝ C := by
  obtain ⟨t, ht, hut⟩ := h
  have htv : t • v ∈ vectorSpan ℝ C := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hut huC
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ C).smul_mem t⁻¹ htv

private lemma tendsto_add_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : Tendsto (fun t : ℝ ↦ u + t • v) (𝓝 (0 : ℝ)) (𝓝 u) := by
  have hcont : Continuous (fun t : ℝ ↦ u + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto

private lemma vectorSpan_inter_eq_inf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} {u : E}
    (huS : u ∈ intrinsicInterior ℝ S) (huT : u ∈ intrinsicInterior ℝ T) :
    vectorSpan ℝ (S ∩ T) = vectorSpan ℝ S ⊓ vectorSpan ℝ T := by
  refine le_antisymm (le_inf (vectorSpan_mono ℝ inter_subset_left)
    (vectorSpan_mono ℝ inter_subset_right)) fun v ⟨hvS, hvT⟩ ↦ ?_
  have hEvS := (TauCeti.mem_intrinsicInterior_iff_eventually.mp huS).2
  have hEvT := (TauCeti.mem_intrinsicInterior_iff_eventually.mp huT).2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_add_smul_zero u v).eventually (hEvS.and hEvT))
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ_pos
  have huS_mem := intrinsicInterior_subset huS
  have huT_mem := intrinsicInterior_subset huT
  have hutS : u + t • v ∈ affineSpan ℝ S := by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (direction_affineSpan ℝ S ▸ hvS)) (subset_affineSpan ℝ S huS_mem)
  have hutT : u + t • v ∈ affineSpan ℝ T := by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (direction_affineSpan ℝ T ▸ hvT)) (subset_affineSpan ℝ T huT_mem)
  exact mem_vectorSpan_of_eventually_mem_add ⟨huS_mem, huT_mem⟩
    ⟨t, ht_pos, (hδ ht_ball).1 hutS, (hδ ht_ball).2 hutT⟩

private lemma mem_vectorSpan_maxSubdivision_cell_of_linear_zero {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    {Q F S : Set E} (hQ : Convex.IsPolytope Q) (hF : Convex.IsFace Q F)
    (ℓ : ι → (E →ᵃ[ℝ] ℝ)) {u : E} (huF : u ∈ intrinsicInterior ℝ F)
    (hS : S ∈ Convex.subdivisionRestrict (Convex.maxSubdivision Q ℓ) F)
    (huS : u ∈ intrinsicInterior ℝ S)
    {v : E} (hvF : v ∈ vectorSpan ℝ F) (hvℓ : ∀ i : ι, (ℓ i).linear v = 0) :
    v ∈ vectorSpan ℝ S := by
  classical
  have huS_mem : u ∈ S := intrinsicInterior_subset huS
  have huF_mem : u ∈ F := intrinsicInterior_subset huF
  have hS_mem_max : S ∈ Convex.maxSubdivision Q ℓ := by
    have : Nonempty ι := by
      obtain ⟨⟨C, hC, _⟩, _⟩ := Convex.mem_subdivisionRestrict_iff.mp hS
      obtain ⟨i, _, _, _⟩ := (Convex.mem_maxSubdivision_iff hQ ℓ).mp hC; exact ⟨i⟩
    exact (Convex.isPolyhedralSubdivision_maxSubdivision hQ ℓ).subdivisionRestrict_subset hF hS
  obtain ⟨i₀, _, hSface_i₀, hSne⟩ := (Convex.mem_maxSubdivision_iff hQ ℓ).mp hS_mem_max
  obtain ⟨m, gQ, hQeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨⟨u, hF.subset huF_mem⟩, hQ⟩).isConvexPolyhedron
  let gL : ι → (E →ᴬ[ℝ] ℝ) := fun j ↦
    ⟨ℓ j - ℓ i₀, (ℓ j - ℓ i₀).continuous_of_finiteDimensional⟩
  let gCell : Fin m ⊕ ι → (E →ᴬ[ℝ] ℝ) := Sum.elim gQ gL
  have hCelleq : Convex.maxCell Q ℓ i₀ = {x | ∀ k : Fin m ⊕ ι, gCell k x ≤ 0} := by
    ext x
    simp only [Convex.mem_maxCell_iff, hQeq, Set.mem_ofPred_eq, Sum.forall, gCell,
      Sum.elim_inl, Sum.elim_inr, gL, ContinuousAffineMap.coe_mk, FunLike.coe_sub, Pi.sub_apply,
      sub_nonpos]
  have hSeq := Convex.isFace_eq_inter_tight_defining gCell hCelleq hSface_i₀ hSne
  have hℓ_const : ∀ (j : ι) (t : ℝ), ℓ j (u + t • v) = ℓ j u := fun j t ↦ by
    have h := (ℓ j).map_vadd u (t • v)
    simp only [vadd_eq_add, map_smul, hvℓ j, smul_zero, zero_add] at h
    rw [add_comm] at h; exact h
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_add_smul_zero u v).eventually (TauCeti.mem_intrinsicInterior_iff_eventually.mp huF).2)
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hut_affF : u + t • v ∈ affineSpan ℝ F := by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (direction_affineSpan ℝ F ▸ hvF)) (subset_affineSpan ℝ F huF_mem)
  have hutF : u + t • v ∈ F := hδ
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ_pos)
    hut_affF
  have hutS : u + t • v ∈ S := by
    rw [hSeq]
    refine ⟨⟨hF.subset hutF, fun j ↦ by
      rw [hℓ_const j t, hℓ_const i₀ t]; exact (hSface_i₀.subset huS_mem).2 j⟩, fun k hk ↦ ?_⟩
    cases k with
    | inl a =>
      have hga_nonneg : ∀ y ∈ F, 0 ≤ (-(gQ a).toAffineMap) y := fun y hyF ↦ by
        have hyQ : y ∈ Q := hF.subset hyF; rw [hQeq] at hyQ; simpa using hyQ a
      have hga_u : (-(gQ a).toAffineMap) u = 0 := by
        simpa [gCell] using hk u huS_mem
      have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (g := -(gQ a).toAffineMap) hga_nonneg huF hga_u hutF
      simpa [gCell] using h0
    | inr j => simpa [gCell, gL, hℓ_const j t, hℓ_const i₀ t] using hk u huS_mem
  exact mem_vectorSpan_of_eventually_mem_add huS_mem ⟨t, ht_pos, hutS⟩

private lemma continuous_switchL {P : Type*} [PartialOrder P] [Finite P]
    (I : LowerSet P) (q : P) : Continuous (switchL P I q) := by
  classical
  have := Fintype.ofFinite P
  let _ : Fintype (SwitchLowerChain P I q) := Fintype.ofFinite _
  exact continuous_pwMax (switchLowerAff P I q)

private lemma continuous_switchU {P : Type*} [PartialOrder P] [Finite P]
    (q : P) : Continuous (switchU P q) := by
  classical
  have := Fintype.ofFinite P
  let _ : Fintype (SwitchUpperIndex P q) := Fintype.ofFinite _
  have hEq : switchU P q = fun u ↦ -Convex.pwMax (fun r ↦ -switchUpperAff P q r) u := by
    funext u; exact Convex.pwMin_eq_neg_pwMax_neg (switchUpperAff P q) u
  rw [hEq]
  exact (continuous_pwMax (fun r ↦ -switchUpperAff P q r)).neg

private lemma convexOn_switchL {P : Type*} [PartialOrder P] [Finite P]
    (I : LowerSet P) (q : P) : ConvexOn ℝ (switchBase P I q) (switchL P I q) := by
  refine ⟨(isPolytope_switchBase P I q).convex, fun x _ y _ a b ha hb _ ↦ ?_⟩
  rw [switchL_le_iff]; intro K
  have hlin : switchLowerAff P I q K (a • x + b • y) =
      a * switchLowerAff P I q K x + b * switchLowerAff P I q K y := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (switchLowerAff_le_switchL P I q K x) ha)
    (mul_le_mul_of_nonneg_left (switchLowerAff_le_switchL P I q K y) hb)

private lemma concaveOn_switchU {P : Type*} [PartialOrder P] [Finite P]
    (I : LowerSet P) (q : P) : ConcaveOn ℝ (switchBase P I q) (switchU P q) := by
  refine ⟨(isPolytope_switchBase P I q).convex, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [le_switchU_iff]; intro r
  have haff : switchUpperAff P q r (a • x + b • y) =
      a * switchUpperAff P q r x + b * switchUpperAff P q r y := by
    cases r with | none => simp; linarith | some r => simp
  rw [haff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (switchU_le_switchUpperAff P q r x) ha)
    (mul_le_mul_of_nonneg_left (switchU_le_switchUpperAff P q r y) hb)

/-- **Fourier's Transversality Theorem**: for any finite poset `P`, order ideal `I`, and minimal
element `q` of `P \ I` (`q ∉ I ∧ ∀ p, p < q → p ∈ I`), the lower and upper switch subdivisions
`Order.switchS P I q` and `Order.switchT P I q` are transverse relative to every nonempty face of
the switch base `Order.switchBase P I q`. -/
theorem areTransverseSubdivisions_switch (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {I : LowerSet P} {q : P} (hq : q ∉ I ∧ ∀ p, p < q → p ∈ I) :
    Convex.AreTransverseSubdivisions (switchBase P I q) (switchS P I q) (switchT P I q) := by
  let _ : Fintype (SwitchLowerChain P I q) := Fintype.ofFinite _
  let _ : Fintype (SwitchUpperIndex P q) := Fintype.ofFinite _
  have hBpoly := isPolytope_switchBase P I q
  have hSsub := isPolyhedralSubdivision_switchS P I q
  have hTsub := isPolyhedralSubdivision_switchT P I q
  intro F hF hFne u huF S hS huS T hT huT
  have huF_mem : u ∈ F := intrinsicInterior_subset huF
  have hFconv : Convex ℝ F := hF.convex hBpoly.convex
  rcases eq_or_lt_of_le (switchL_le_switchU P hq.1 (hF.subset huF_mem)) with hEq | hLt
  · have hUL_conc : ConcaveOn ℝ F (fun x ↦ switchU P q x - switchL P I q x) :=
      ((concaveOn_switchU I q).subset hF.subset hFconv).add
        ((convexOn_switchL I q).subset hF.subset hFconv).neg
    have hL_eq_U : ∀ x ∈ F, switchL P I q x = switchU P q x := fun x hx ↦ by
      linarith [eq_zero_on_of_concaveOn_of_mem_intrinsicInterior hUL_conc
        (fun y hy ↦ sub_nonneg.mpr (switchL_le_switchU P hq.1 (hF.subset hy)))
        huF (sub_eq_zero.mpr hEq.symm) x hx]
    have hL_aff : Convex.IsAffineOn (switchL P I q) F :=
      isAffineOn_of_convexOn_and_concaveOn hFne
        ((convexOn_switchL I q).subset hF.subset hFconv)
        (((concaveOn_switchU I q).subset hF.subset hFconv).congr fun x hx ↦ (hL_eq_U x hx).symm)
    have hU_aff : Convex.IsAffineOn (switchU P q) F := by
      obtain ⟨φ, hφ⟩ := hL_aff; exact ⟨φ, fun x hx ↦ (hL_eq_U x hx).symm.trans (hφ x hx)⟩
    have hSF : F ∈ Convex.subdivisionRestrict (switchS P I q) F :=
      ((Convex.mem_maxSubdivision_restrict_top_iff hBpoly hF (switchLowerAff P I q)).mpr
        ⟨Subset.rfl, hFconv, hFne, rfl, hL_aff, fun _ hDF _ _ _ _ hFD ↦ Subset.antisymm hDF hFD⟩).1
    have hTF : F ∈ Convex.subdivisionRestrict (switchT P I q) F :=
      ((Convex.mem_minSubdivision_restrict_top_iff hBpoly hF (switchUpperAff P q)).mpr
        ⟨Subset.rfl, hFconv, hFne, rfl, hU_aff, fun _ hDF _ _ _ _ hFD ↦ Subset.antisymm hDF hFD⟩).1
    have hS_eq : S = F := by_contra fun hne ↦ Set.disjoint_left.mp
      ((hSsub.restrict hF).disjoint_intrinsicInterior hS hSF hne) huS huF
    have hT_eq : T = F := by_contra fun hne ↦ Set.disjoint_left.mp
      ((hTsub.restrict hF).disjoint_intrinsicInterior hT hTF hne) huT huF
    rw [hS_eq, hT_eq, inter_self]
  · set θ : ℝ := (switchL P I q u + switchU P q u) / 2
    have hL_lt_θ : switchL P I q u < θ := by dsimp [θ]; linarith
    have hθ_lt_U : θ < switchU P q u := by dsimp [θ]; linarith
    have hθ_pos : 0 < θ := lt_of_le_of_lt (switchL_nonneg P I q u) hL_lt_θ
    have hθ_lt_one : θ < 1 := lt_of_lt_of_le hθ_lt_U (switchU_le_one P q u)
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
    have hsup_eq : vectorSpan ℝ S ⊔ vectorSpan ℝ T = vectorSpan ℝ F := by
      refine le_antisymm (sup_le (vectorSpan_mono ℝ ((hSsub.restrict hF).subset_of_mem hS))
        (vectorSpan_mono ℝ ((hTsub.restrict hF).subset_of_mem hT))) fun d hdF ↦ ?_
      have hEvF := (TauCeti.mem_intrinsicInterior_iff_eventually.mp huF).2
      have hEvL : ∀ᶠ x in 𝓝 u, switchL P I q x < θ :=
        (isOpen_lt (continuous_switchL I q) continuous_const).mem_nhds hL_lt_θ
      have hEvU : ∀ᶠ x in 𝓝 u, θ < switchU P q x :=
        (isOpen_lt continuous_const (continuous_switchU q)).mem_nhds hθ_lt_U
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
        ((tendsto_add_smul_zero u d).eventually (hEvF.and (hEvL.and hEvU)))
      let ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos
      set u' := u + ε • d
      have hu'_aff : u' ∈ affineSpan ℝ F := by
        rw [show u' = ε • d +ᵥ u by simp [u', vadd_eq_add, add_comm]]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε (direction_affineSpan ℝ F ▸ hdF))
          (subset_affineSpan ℝ F huF_mem)
      have hu'F : u' ∈ F := (hδ hε_ball).1 hu'_aff
      have hu'_L : switchL P I q u' < θ := (hδ hε_ball).2.1
      have hu'_U : θ < switchU P q u' := (hδ hε_ball).2.2
      have hmem_F_split : ∀ {x : {p : P // p ≠ q} → ℝ}, x ∈ F →
          θ⁻¹ • splitMinus I q θ x ∈ F ∧ (1 - θ)⁻¹ • splitPlus I q θ x ∈ F := fun {x} hxF ↦ by
        have hxB : x ∈ switchBase P I q := hF.subset hxF
        have hw1 := inv_smul_splitMinus_mem hθ_pos hxB
        have hw2 := inv_smul_splitPlus_mem hθ_lt_one hxB
        have hcombo : (1 - (1 - θ)) • (θ⁻¹ • splitMinus I q θ x) +
            (1 - θ) • ((1 - θ)⁻¹ • splitPlus I q θ x) = x := by
          rw [sub_sub_cancel, smul_smul, smul_smul, mul_inv_cancel₀ hθ_pos.ne',
            mul_inv_cancel₀ h1θ_pos.ne', one_smul, one_smul]
          exact splitMinus_add_splitPlus θ hxB
        have hIoo : 1 - θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1θ_pos, sub_lt_self 1 hθ_pos⟩
        exact ⟨hF.mem_left_of_open_combo hw1 hw2 hIoo (hcombo.symm ▸ hxF),
          hF.mem_right_of_open_combo hw1 hw2 hIoo (hcombo.symm ▸ hxF)⟩
      have hw_u := hmem_F_split huF_mem
      have hw_u' := hmem_F_split hu'F
      let dMinus := ε⁻¹ • (splitMinus I q θ u' - splitMinus I q θ u)
      let dPlus := ε⁻¹ • (splitPlus I q θ u' - splitPlus I q θ u)
      have hd_eq : dPlus + dMinus = d := by
        dsimp [dPlus, dMinus]
        rw [← smul_add,
          show (splitPlus I q θ u' - splitPlus I q θ u) +
              (splitMinus I q θ u' - splitMinus I q θ u) =
            (splitMinus I q θ u' + splitPlus I q θ u') -
              (splitMinus I q θ u + splitPlus I q θ u) by abel,
          splitMinus_add_splitPlus θ (hF.subset hu'F),
          splitMinus_add_splitPlus θ (hF.subset huF_mem),
          show u' - u = ε • d by simp [u'], smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      have hdMinus_F : dMinus ∈ vectorSpan ℝ F := by
        have hEq' : dMinus =
            (ε⁻¹ * θ) • (θ⁻¹ • splitMinus I q θ u' - θ⁻¹ • splitMinus I q θ u) := by
          dsimp [dMinus]; rw [← smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hθ_pos.ne', mul_one]
        rw [hEq']; exact (vectorSpan ℝ F).smul_mem _ (vsub_mem_vectorSpan ℝ hw_u'.1 hw_u.1)
      have hdPlus_F : dPlus ∈ vectorSpan ℝ F := by
        have hEq' : dPlus = (ε⁻¹ * (1 - θ)) •
            ((1 - θ)⁻¹ • splitPlus I q θ u' - (1 - θ)⁻¹ • splitPlus I q θ u) := by
          dsimp [dPlus]
          rw [← smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ h1θ_pos.ne', mul_one]
        rw [hEq']; exact (vectorSpan ℝ F).smul_mem _ (vsub_mem_vectorSpan ℝ hw_u'.2 hw_u.2)
      have hdPlus_S : dPlus ∈ vectorSpan ℝ S :=
        mem_vectorSpan_maxSubdivision_cell_of_linear_zero hBpoly hF (switchLowerAff P I q)
          huF hS huS hdPlus_F fun K ↦ by
            change ∑ p ∈ K.1, dPlus p = 0
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            simp only [dPlus, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              splitPlus_eq_zero_of_lt_q (hF.subset hu'F) hu'_L (K.2.1 p hp).1 (K.2.1 p hp).2,
              splitPlus_eq_zero_of_lt_q (hF.subset huF_mem) hL_lt_θ (K.2.1 p hp).1 (K.2.1 p hp).2,
              sub_self, mul_zero]
      have hdMinus_T : dMinus ∈ vectorSpan ℝ T :=
        mem_vectorSpan_maxSubdivision_cell_of_linear_zero hBpoly hF (fun r ↦ -switchUpperAff P q r)
          huF hT huT hdMinus_F fun r ↦ by
            cases r with
            | none => simp [switchUpperAff]
            | some r =>
              change -dMinus r.1 = 0
              simp only [dMinus, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
                splitMinus_eq_theta_of_gt_q hq.1 hu'_U r.2,
                splitMinus_eq_theta_of_gt_q hq.1 hθ_lt_U r.2, sub_self, mul_zero, neg_zero]
      exact hd_eq ▸ Submodule.add_mem_sup hdPlus_S hdMinus_T
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ S) (vectorSpan ℝ T)
    rw [hsup_eq, ← vectorSpan_inter_eq_inf huS huT] at hfr
    simp only [Convex.affineDim_def]; omega

end Transversality

/-! ### Concrete non-vacuity witnesses on `Fin 2` -/

section Witnesses

/-- Concrete positive witness on the nontrivial 2-element chain `Fin 2`: for `I = LowerSet.Iic 0`
and `q = 1`, the vector with coordinate `1 / 2` at `0` lies in `Order.switchBase (Fin 2) I 1`. -/
theorem switchBase_fin_two_mem :
    (fun _ : {p : Fin 2 // p ≠ 1} ↦ (1 / 2 : ℝ)) ∈
      switchBase (Fin 2) (LowerSet.Iic (0 : Fin 2)) 1 := by
  refine ⟨fun _ _ ↦ by norm_num, fun r hr ↦ False.elim <| hr ?_,
    fun r _ hr _ _ ↦ False.elim <| hr ?_, fun r hr _ _ _ ↦ False.elim <| hr ?_,
    fun K _ _ ↦ ?_⟩
  · change r.1 ≤ 0; fin_cases r; decide
  · change r.1 ≤ 0; fin_cases r; decide
  · change r.1 ≤ 0; fin_cases r; decide
  · calc
      ∑ _p ∈ K, (1 / 2 : ℝ) = (K.card : ℝ) * (1 / 2 : ℝ) := by simp
      _ ≤ (Fintype.card {p : Fin 2 // p ≠ 1} : ℝ) * (1 / 2 : ℝ) := by
        gcongr; exact_mod_cast Finset.card_le_univ K
      _ ≤ 1 := by
        have hcard : Fintype.card {p : Fin 2 // p ≠ 1} = 1 := by decide
        rw [hcard]; norm_num

/-- Concrete negative witness on `Fin 2`: for `I = LowerSet.Iic 0` and `q = 1`, the vector with
coordinate `2` at `0` violates the chain-sum bound `≤ 1` and lies outside `Order.switchBase`. -/
theorem switchBase_fin_two_notMem :
    (fun _ : {p : Fin 2 // p ≠ 1} ↦ (2 : ℝ)) ∉
      switchBase (Fin 2) (LowerSet.Iic (0 : Fin 2)) 1 := by
  intro hx
  let p₀ : {p : Fin 2 // p ≠ 1} := ⟨0, by decide⟩
  have h0 : p₀ ∈ switchBaseIdeal (LowerSet.Iic (0 : Fin 2)) 1 :=
    mem_switchBaseIdeal_iff.mpr (le_rfl : (0 : Fin 2) ≤ 0)
  have hle := hx.2.2.2.2 {p₀} (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ h0) (by simp)
  norm_num at hle

/-- Active non-vacuity witness for `Order.areTransverseSubdivisions_switch` on the nontrivial
poset `Fin 2` at `I = LowerSet.Iic 0` and `q = 1`. -/
theorem areTransverseSubdivisions_switch_fin_two :
    Convex.AreTransverseSubdivisions
      (switchBase (Fin 2) (LowerSet.Iic (0 : Fin 2)) 1)
      (switchS (Fin 2) (LowerSet.Iic (0 : Fin 2)) 1)
      (switchT (Fin 2) (LowerSet.Iic (0 : Fin 2)) 1) :=
  areTransverseSubdivisions_switch (Fin 2)
    ⟨by change ¬ (1 : Fin 2) ≤ 0; decide, fun p hp ↦ by
      change p ≤ 0; fin_cases p <;> simp_all⟩

end Witnesses

end Order
