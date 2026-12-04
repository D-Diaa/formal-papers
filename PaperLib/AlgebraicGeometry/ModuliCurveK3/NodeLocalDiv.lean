/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SmoothFinDiv
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.NodeKrull

/-!
# Local Node Charts, Node Positions, and Krull Divisibility at Chain Nodes

This module constructs the local node homomorphism `nodeLocHom i hi : D.finChart →+* nodeSubring K
D.e` at every node `(i, hi : i + 1 < D.g)` of a twisted elliptic chain `D : TwistedChainSpec K E`,
builds the pulled-back node coordinates `(uA, vA, wA)` satisfying `uA * vA = wA * tA ^ D.e`,
defines the node position `nodePos i hi Q : ℚ` with `0 < nodePos i hi Q < D.e`, and instantiates
`AlgebraicGeometry.node_krull_div_abstract` at every node.

## Main declarations

* `AlgebraicGeometry.nodeScalar`: diagonal `K⟦T⟧`-scalar embedding into `nodeSubring K e`.
* `AlgebraicGeometry.nodePullback_nodeGenU` and `AlgebraicGeometry.nodePullback_nodeGenV`: images
  of `nodeGenU 1` and `nodeGenV 1` under `nodePullback he u₀`.
* `AlgebraicGeometry.TwistedChainSpec.nodeLocHom`: local ring homomorphism `D.finChart →+*
  nodeSubring K D.e` at node `(i, hi)`.
* `AlgebraicGeometry.TwistedChainSpec.exists_node_coords`: construction of local node coordinates
  `(uA, vA, wA)` satisfying `uA * vA = wA * tA ^ D.e`, `ev_node wA ≠ 0`, `Φ uA = nodeGenU * α`,
  `Φ vA = nodeGenV * β` with units `α, β`.
* `AlgebraicGeometry.TwistedChainSpec.nodePos`, `nodePos_pos`, and `nodePos_lt_e`: rational node
  position in `(0, D.e)` for places specializing to node `(i, hi)`.
* `AlgebraicGeometry.TwistedChainSpec.node_krull_div`: Krull-intersection divisibility on
  `D.finChart` at every node `(i, hi)`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section NodePullbackCoords

/-- Diagonal embedding `K⟦T⟧ →+* nodeSubring K e` sending `c` to `∑ c_n (X Y)^n`. -/
noncomputable def nodeScalar (K : Type u) [Field K] (e : ℕ) :
    PowerSeries K →+* nodeSubring K e where
  toFun c :=
    ⟨PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦ if a = b then PowerSeries.coeff a c else 0, by
      intro a b hne
      simp only [PowerSeries.coeff_mk] at hne
      have hab : a = b := by by_contra h; exact hne (by simp [h])
      subst hab; simp⟩
  map_one' := by
    apply Subtype.ext; ext b a
    simp only [PowerSeries.coeff_mk, OneMemClass.coe_one, PowerSeries.coeff_one]
    by_cases hb : b = 0
    · subst hb; by_cases ha : a = 0 <;> simp [ha]
    · by_cases hab : a = b
      · subst hab; simp [hb]
      · simp [hb, hab]
  map_zero' := by
    apply Subtype.ext; ext b a; simp
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext b a
    simp only [PowerSeries.coeff_mk, map_add]
    by_cases hab : a = b <;> simp [hab]
  map_mul' c₁ c₂ := by
    apply Subtype.ext; ext b a
    simp only [PowerSeries.coeff_mk, Subring.coe_mul, PowerSeries.coeff_mul, map_sum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rw [Finset.sum_eq_single pq]
      · simp
      · intro rs hrs hne
        by_cases h1 : rs.1 = pq.1
        · have h2 : rs.2 ≠ pq.2 := fun h ↦ hne (Prod.ext h1 h)
          simp [h2]
        · simp [h1]
      · intro hnot; exact absurd hpq hnot
    · simp only [hab, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      refine Finset.sum_eq_zero fun rs hrs ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
      split_ifs with h1 h2
      · exfalso; exact hab (by omega)
      · ring
      · ring
      · ring

variable {K : Type u} [Field K]

@[simp]
theorem twistedNodeToLeft_nodeScalar {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (c : PowerSeries K) :
    twistedNodeToLeft K he u₀ (nodeScalar K e c) =
      PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
  ext j n
  change (PowerSeries.coeff j (nodeToLeft K he (nodeScalar K e c))).coeff n = _
  rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_map, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  simp only [nodeScalar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    split_ifs with hnn heq
    · exfalso
      have h1 : (e : ℤ) * n + (j : ℤ) = (j : ℤ) := by
        have := Int.toNat_of_nonneg hnn; omega
      have h2 : (e : ℤ) * n = 0 := by omega
      exact hn ((mul_eq_zero.mp h2).resolve_left (by omega))
    · rfl
    · rfl

@[simp]
theorem twistedNodeToRight_nodeScalar {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (c : PowerSeries K) :
    twistedNodeToRight K he u₀ (nodeScalar K e c) =
      PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
  have hraw : nodeToRight K he (nodeScalar K e c) =
      PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
    ext j n
    rw [coeff_coeff_nodeToRight, PowerSeries.coeff_map, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    simp only [nodeScalar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      split_ifs with hnn heq
      · exfalso
        have h1 : (e : ℤ) * n + (j : ℤ) = (j : ℤ) := by
          have := Int.toNat_of_nonneg hnn; omega
        have h2 : (e : ℤ) * n = 0 := by omega
        exact hn ((mul_eq_zero.mp h2).resolve_left (by omega))
      · rfl
      · rfl
  change twistSeries u₀ (nodeToRight K he (nodeScalar K e c)) = _
  rw [hraw]
  ext j n
  rw [PowerSeries.coeff_map, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
  rw [coeff_coeff_twistSeries]
  by_cases hn : n = 0
  · subst hn
    simp only [zpow_zero, Units.val_one, PowerSeries.coeff_one, PowerSeries.coeff_map,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single, ↓reduceIte]
    rw [Finset.sum_eq_single (0, j)]
    · simp
    · intro pq hpq hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      have hp0 : pq.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [hp0]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j)) hnot
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [PowerSeries.coeff_map, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    simp [hn]

@[simp]
theorem nodeScalar_X (e : ℕ) : nodeScalar K e PowerSeries.X = nodeGenT K e := by
  apply Subtype.ext; ext b a
  simp only [nodeScalar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  change _ = PowerSeries.coeff a
    (PowerSeries.coeff b (PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X))
  cases b with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, mul_zero,
      map_zero]
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  | succ b =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, PowerSeries.coeff_X]
      by_cases ha : a = 1
      · subst ha; simp
      · simp [ha]
    · simp only [hb, ↓reduceIte, map_zero]
      by_cases hab : a = b + 1
      · subst hab; simp [PowerSeries.coeff_X, hb]
      · simp [hab]

@[simp]
theorem nodePullback_nodeGenU {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    nodePullback he u₀ (nodeGenU K le_rfl) = nodeGenU K he := by
  apply injective_twistedNodeToLeft he u₀
  rw [twistedNodeToLeft_nodePullback]
  change substUnitPow he u₀ (nodeToLeft K le_rfl (nodeGenU K le_rfl)) =
    nodeToLeft K he (nodeGenU K he)
  rw [nodeToLeft_nodeGenU, nodeToLeft_nodeGenU, substUnitPow_C]

@[simp]
theorem nodePullback_nodeGenT {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    nodePullback he u₀ (nodeGenT K 1) = nodeScalar K e u₀.1 * nodeGenT K e ^ e := by
  apply injective_twistedNodeToLeft he u₀
  rw [twistedNodeToLeft_nodePullback, map_mul, map_pow, twistedNodeToLeft_nodeScalar]
  change substUnitPow he u₀ (nodeToLeft K le_rfl (nodeGenT K 1)) =
    PowerSeries.map (algebraMap K (LaurentSeries K)) u₀.1 *
      (nodeToLeft K he (nodeGenT K e)) ^ e
  rw [nodeToLeft_nodeGenT, nodeToLeft_nodeGenT, substUnitPow_X, map_mul, map_pow,
    PowerSeries.map_X]

@[simp]
theorem nodePullback_nodeGenV {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    nodePullback he u₀ (nodeGenV K le_rfl) = nodeGenV K he * nodeScalar K e u₀.1 := by
  have hrel1 : nodeGenU K le_rfl * nodeGenV K le_rfl = nodeGenT K 1 := by
    apply Subtype.ext
    change PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ 1) *
        (PowerSeries.X : PowerSeries (PowerSeries K)) ^ 1 =
      PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X
    simp
  have hrel_e : nodeGenU K he * nodeGenV K he = nodeGenT K e ^ e := by
    apply Subtype.ext
    change PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ e) *
        (PowerSeries.X : PowerSeries (PowerSeries K)) ^ e =
      (PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X) ^ e
    rw [mul_pow, ← map_pow]
  have hmul : nodeGenU K he * nodePullback he u₀ (nodeGenV K le_rfl) =
      nodeGenU K he * (nodeGenV K he * nodeScalar K e u₀.1) := by
    calc nodeGenU K he * nodePullback he u₀ (nodeGenV K le_rfl)
        = nodePullback he u₀ (nodeGenU K le_rfl * nodeGenV K le_rfl) := by
          rw [map_mul, nodePullback_nodeGenU]
      _ = nodeScalar K e u₀.1 * nodeGenT K e ^ e := by rw [hrel1, nodePullback_nodeGenT]
      _ = nodeScalar K e u₀.1 * (nodeGenU K he * nodeGenV K he) := by rw [hrel_e]
      _ = nodeGenU K he * (nodeGenV K he * nodeScalar K e u₀.1) := by ring
  have hU_ne : nodeGenU K he ≠ 0 := by
    intro h0
    have h1 := congrArg (twistedNodeToLeft K he u₀) h0
    rw [map_zero] at h1
    change nodeToLeft K he (nodeGenU K he) = 0 at h1
    rw [nodeToLeft_nodeGenU] at h1
    have h2 := congrArg (fun s : PowerSeries (LaurentSeries K) ↦
      (PowerSeries.constantCoeff s).coeff 1) h1
    simp at h2
  have hL := congrArg (twistedNodeToLeft K he u₀) hmul
  rw [map_mul, map_mul] at hL
  have hUL_ne : twistedNodeToLeft K he u₀ (nodeGenU K he) ≠ 0 := fun h0 ↦
    hU_ne (injective_twistedNodeToLeft he u₀ (h0.trans (map_zero _).symm))
  exact injective_twistedNodeToLeft he u₀ (mul_left_cancel₀ hUL_ne hL)

/-- Factoring an element of `nodeSubring K 1` vanishing mod `X` as `nodeGenU 1 * α₁`. -/
private theorem nodeSubring_one_dvd_U {h₁ : nodeSubring K 1}
    (hR0 : PowerSeries.constantCoeff (nodeToRight K le_rfl h₁) = 0)
    (hL1 : (PowerSeries.constantCoeff (nodeToLeft K le_rfl h₁)).coeff 1 ≠ 0) :
    ∃ α₁ : nodeSubring K 1, IsUnit α₁ ∧ h₁ = nodeGenU K le_rfl * α₁ := by
  have h0b : ∀ b : ℕ, PowerSeries.coeff 0 (PowerSeries.coeff b h₁.1) = 0 := fun b ↦ by
    have h := congrArg (fun s : LaurentSeries K ↦ s.coeff (b : ℤ)) hR0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToRight] at h
    simpa using h
  let α₁ : nodeSubring K 1 :=
    ⟨PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦
      PowerSeries.coeff (a + 1) (PowerSeries.coeff b h₁.1),
      fun _ _ _ ↦ by simp⟩
  have heq : h₁ = nodeGenU K le_rfl * α₁ := by
    apply Subtype.ext; ext b a
    change PowerSeries.coeff a (PowerSeries.coeff b h₁.1) =
      PowerSeries.coeff a (PowerSeries.coeff b
        (PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ 1) * α₁.1))
    rw [pow_one, PowerSeries.coeff_C_mul]
    cases a with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact h0b b
    | succ a =>
      rw [PowerSeries.coeff_succ_X_mul]; simp [α₁]
  have hα00 : PowerSeries.constantCoeff (PowerSeries.constantCoeff α₁.1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [α₁, PowerSeries.coeff_mk]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToLeft] at hL1
    simpa using hL1
  have hunit : IsUnit α₁ := by
    have hu_ps : IsUnit α₁.1 := by
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
      exact isUnit_iff_ne_zero.mpr hα00
    obtain ⟨u, hu⟩ := hu_ps
    exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (PowerSeries (PowerSeries K))ˣ).1,
      fun _ _ _ ↦ by simp⟩,
      Subtype.ext (by change α₁.1 * (u⁻¹).1 = 1; rw [← hu]; exact Units.mul_inv u)⟩
  exact ⟨α₁, hunit, heq⟩

/-- Factoring an element of `nodeSubring K 1` vanishing mod `Y` as `nodeGenV 1 * β₁`. -/
private theorem nodeSubring_one_dvd_V {h₁ : nodeSubring K 1}
    (hL0 : PowerSeries.constantCoeff (nodeToLeft K le_rfl h₁) = 0)
    (hR1 : (PowerSeries.constantCoeff (nodeToRight K le_rfl h₁)).coeff 1 ≠ 0) :
    ∃ β₁ : nodeSubring K 1, IsUnit β₁ ∧ h₁ = nodeGenV K le_rfl * β₁ := by
  have ha0 : ∀ a : ℕ, PowerSeries.coeff a (PowerSeries.coeff 0 h₁.1) = 0 := fun a ↦ by
    have h := congrArg (fun s : LaurentSeries K ↦ s.coeff (a : ℤ)) hL0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToLeft] at h
    simpa using h
  let β₁ : nodeSubring K 1 :=
    ⟨PowerSeries.mk fun b ↦ PowerSeries.coeff (b + 1) h₁.1, fun _ _ _ ↦ by simp⟩
  have heq : h₁ = nodeGenV K le_rfl * β₁ := by
    apply Subtype.ext; ext b a
    change PowerSeries.coeff a (PowerSeries.coeff b h₁.1) =
      PowerSeries.coeff a (PowerSeries.coeff b ((PowerSeries.X : PowerSeries (PowerSeries K)) ^ 1 *
        β₁.1))
    rw [pow_one]
    cases b with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
        map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact ha0 a
    | succ b =>
      rw [PowerSeries.coeff_succ_X_mul]; simp [β₁]
  have hβ00 : PowerSeries.constantCoeff (PowerSeries.constantCoeff β₁.1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [β₁, PowerSeries.coeff_mk]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToRight] at hR1
    simpa using hR1
  have hunit : IsUnit β₁ := by
    have hu_ps : IsUnit β₁.1 := by
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
      exact isUnit_iff_ne_zero.mpr hβ00
    obtain ⟨u, hu⟩ := hu_ps
    exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : (PowerSeries (PowerSeries K))ˣ).1,
      fun _ _ _ ↦ by simp⟩,
      Subtype.ext (by change β₁.1 * (u⁻¹).1 = 1; rw [← hu]; exact Units.mul_inv u)⟩
  exact ⟨β₁, hunit, heq⟩

end NodePullbackCoords

namespace TwistedChainSpec

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (D : TwistedChainSpec K E)

section NodeChart

/-- Existence of the unique node series in `nodeSubring K D.e` for any `z : D.finChart` at node
`(i, hi)`. -/
theorem exists_nodeLoc (i : ℕ) (hi : i + 1 < D.g) (z : D.finChart) :
    ∃ h : nodeSubring K D.e,
      twistedNodeToLeft K D.he D.u₀ h =
        PowerSeries.map (placeLaurentHom D.hE D.q D.huq).toRingHom ((D.finPre z).1 ⟨i, by omega⟩) ∧
      twistedNodeToRight K D.he D.u₀ h =
        PowerSeries.map (placeLaurentHom D.hE D.p D.hup).toRingHom
          ((D.finPre z).1 ⟨i + 1, hi⟩) := by
  obtain ⟨m, hm⟩ := (D.finPre z).2
  exact hm.2 i hi

/-- The local formal node homomorphism `D.finChart →+* nodeSubring K D.e` at node `(i, hi)`. -/
noncomputable def nodeLocHom (i : ℕ) (hi : i + 1 < D.g) :
    D.finChart →+* nodeSubring K D.e where
  toFun z := Classical.choose (D.exists_nodeLoc i hi z)
  map_one' := by
    apply injective_twistedNodeToLeft D.he D.u₀
    rw [(Classical.choose_spec (D.exists_nodeLoc i hi 1)).1, D.finPre_one, map_one]
    exact map_one _
  map_zero' := by
    apply injective_twistedNodeToLeft D.he D.u₀
    rw [(Classical.choose_spec (D.exists_nodeLoc i hi 0)).1, D.finPre_zero, map_zero]
    exact map_zero _
  map_add' a b := by
    apply injective_twistedNodeToLeft D.he D.u₀
    rw [(Classical.choose_spec (D.exists_nodeLoc i hi (a + b))).1, map_add,
      (Classical.choose_spec (D.exists_nodeLoc i hi a)).1,
      (Classical.choose_spec (D.exists_nodeLoc i hi b)).1, D.finPre_add]
    exact map_add _ _ _
  map_mul' a b := by
    apply injective_twistedNodeToLeft D.he D.u₀
    rw [(Classical.choose_spec (D.exists_nodeLoc i hi (a * b))).1, map_mul,
      (Classical.choose_spec (D.exists_nodeLoc i hi a)).1,
      (Classical.choose_spec (D.exists_nodeLoc i hi b)).1, D.finPre_mul]
    exact map_mul _ _ _

@[simp]
theorem twistedNodeToLeft_nodeLocHom (i : ℕ) (hi : i + 1 < D.g) (z : D.finChart) :
    twistedNodeToLeft K D.he D.u₀ (D.nodeLocHom i hi z) =
      PowerSeries.map (placeLaurentHom D.hE D.q D.huq).toRingHom ((D.finPre z).1 ⟨i, by omega⟩) :=
  (Classical.choose_spec (D.exists_nodeLoc i hi z)).1

@[simp]
theorem twistedNodeToRight_nodeLocHom (i : ℕ) (hi : i + 1 < D.g) (z : D.finChart) :
    twistedNodeToRight K D.he D.u₀ (D.nodeLocHom i hi z) =
      PowerSeries.map (placeLaurentHom D.hE D.p D.hup).toRingHom ((D.finPre z).1 ⟨i + 1, hi⟩) :=
  (Classical.choose_spec (D.exists_nodeLoc i hi z)).2

/-- Constant coefficient compatibility: `constantCoeff (constantCoeff (nodeLocHom i hi z).1)`
equals `D.smoothFinEv ⟨i, _⟩ D.q D.hOq.symm z`. -/
theorem constantCoeff_nodeLocHom (i : ℕ) (hi : i + 1 < D.g) (z : D.finChart) :
    PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.nodeLocHom i hi z).1) =
      D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm z := by
  have hL := congrArg (fun s : PowerSeries (LaurentSeries K) ↦
    (PowerSeries.constantCoeff s).coeff 0) (D.twistedNodeToLeft_nodeLocHom i hi z)
  have hLHS : (PowerSeries.constantCoeff
      (twistedNodeToLeft K D.he D.u₀ (D.nodeLocHom i hi z))).coeff 0 =
      PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.nodeLocHom i hi z).1) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change (PowerSeries.coeff 0 (nodeToLeft K D.he (D.nodeLocHom i hi z))).coeff 0 = _
    rw [coeff_coeff_nodeToLeft]; simp [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [hLHS] at hL
  have hR : PowerSeries.constantCoeff
      (PowerSeries.map (placeLaurentHom D.hE D.q D.huq).toRingHom ((D.finPre z).1 ⟨i, by omega⟩)) =
      placeLaurentHom D.hE D.q D.huq
        (PowerSeries.constantCoeff ((D.finPre z).1 ⟨i, by omega⟩)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]; rfl
  rw [hR] at hL
  change PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.nodeLocHom i hi z).1) =
    placeEval D.hE D.q (PowerSeries.constantCoeff ((D.finPre z).1 ⟨i, by omega⟩))
  rw [placeEval_eq_coeff_zero D.hE D.q D.huq
    (D.constantCoeff_finPre_mem_integers z ⟨i, by omega⟩ D.hOq.symm)]
  exact hL

/-- `nodeLocHom` sends `PowerSeries K` scalars to `nodeScalar K D.e`. -/
theorem nodeLocHom_powerSeries (i : ℕ) (hi : i + 1 < D.g) (c : PowerSeries K) :
    D.nodeLocHom i hi
      ⟨D.toF (algebraMap (PowerSeries K) _ c), ⟨algebraMap (PowerSeries K) _ c, rfl⟩⟩ =
      nodeScalar K D.e c := by
  apply injective_twistedNodeToLeft D.he D.u₀
  rw [D.twistedNodeToLeft_nodeLocHom, twistedNodeToLeft_nodeScalar]
  have hpre := D.finPre_toF (algebraMap (PowerSeries K)
    (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c)
  change PowerSeries.map (placeLaurentHom D.hE D.q D.huq).toRingHom
    ((D.finPre _).1 ⟨i, by omega⟩) = _
  rw [hpre]
  ext n t
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  change ((placeLaurentHom D.hE D.q D.huq)
    (PowerSeries.coeff n (PowerSeries.map (algebraMap K E) c))).coeff t = _
  rw [PowerSeries.coeff_map, AlgHom.commutes]

/-- `nodeLocHom` of a pulled-back untwisted (`e = 1`) section is `nodePullback D.he D.u₀` of its
untwisted node series. -/
theorem nodeLocHom_pullback (i : ℕ) (hi : i + 1 < D.g) {m : ℕ} {s₁ : Fin D.g → PowerSeries E}
    (hs₁ : s₁ ∈ chainSectionSpace D.hE D.O D.hup D.huq le_rfl D.g m)
    {h₁ : nodeSubring K 1}
    (hh₁ : nodeToLeft K le_rfl h₁ =
      PowerSeries.map (placeLaurentHom D.hE D.q D.huq).toRingHom (s₁ ⟨i, by omega⟩)) :
    let pb := fun k ↦ substUnitPow D.he D.u₀ (s₁ k)
    have hpb := pullback_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hs₁
    D.nodeLocHom i hi ⟨D.toF ⟨pb, ⟨m, hpb⟩⟩, ⟨⟨pb, ⟨m, hpb⟩⟩, rfl⟩⟩ =
      nodePullback D.he D.u₀ h₁ := by
  intro pb hpb
  apply injective_twistedNodeToLeft D.he D.u₀
  rw [D.twistedNodeToLeft_nodeLocHom, twistedNodeToLeft_nodePullback]
  have hpre := D.finPre_toF ⟨pb, ⟨m, hpb⟩⟩
  change PowerSeries.map (placeLaurentHom D.hE D.q D.huq).toRingHom
    ((D.finPre _).1 ⟨i, by omega⟩) = _
  rw [hpre]
  change PowerSeries.map (placeLaurentHom D.hE D.q D.huq).toRingHom
      (substUnitPow D.he D.u₀ (s₁ ⟨i, by omega⟩)) =
    substUnitPow D.he D.u₀ (nodeToLeft K le_rfl h₁)
  rw [hh₁, map_substUnitPow]

/-- Construction of pulled-back node coordinates `(uA, vA, wA)` in `D.finChart` at node `(i, hi)`
satisfying `uA * vA = wA * tA ^ D.e`, `ev_node wA ≠ 0`, `nodeLocHom uA = nodeGenU * α`, and
`nodeLocHom vA = nodeGenV * β` with units `α, β`. -/
theorem exists_node_coords (i : ℕ) (hi : i + 1 < D.g) :
    let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
      ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
    let ev := D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm
    ∃ (uA vA wA : D.finChart) (α β : nodeSubring K D.e),
      IsUnit α ∧ IsUnit β ∧ ev wA ≠ 0 ∧ uA * vA = wA * tA ^ D.e ∧
      D.nodeLocHom i hi uA = nodeGenU K D.he * α ∧
      D.nodeLocHom i hi vA = nodeGenV K D.he * β ∧
      (∃ (m_u : ℕ) (uE : E) (uSec : Fin D.g → PowerSeries E)
          (huSec : uSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m_u),
        uE ∈ riemannRochSpace
          (((ellipticPoleDegree K * m_u : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) ∧
        uE ≠ 0 ∧ D.q.ord uE = 1 ∧ uA.1 = D.toF ⟨uSec, ⟨m_u, huSec⟩⟩ ∧
        ∀ k : Fin D.g, PowerSeries.constantCoeff (uSec k) =
          if k = ⟨i, by omega⟩ then uE else 0) ∧
      (∃ (m_v : ℕ) (vE : E) (vSec : Fin D.g → PowerSeries E)
          (hvSec : vSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m_v),
        vE ∈ riemannRochSpace
          (((ellipticPoleDegree K * m_v : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) ∧
        vE ≠ 0 ∧ D.p.ord vE = 1 ∧ vA.1 = D.toF ⟨vSec, ⟨m_v, hvSec⟩⟩ ∧
        ∀ k : Fin D.g, PowerSeries.constantCoeff (vSec k) =
          if k = ⟨i + 1, hi⟩ then vE else 0) := by
  classical
  dsimp only
  let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
    ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  let ev := D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm
  obtain ⟨m_u, uE, hmu1, huE_mem, huE_ne, huE_ord, huE_p⟩ :=
    exists_elliptic_func_with_orders D.hE D.hgE D.O D.q D.hOq.symm {D.p}
      (by simp [D.hOp]) (by simp [D.hpq.symm]) 1 (fun _ ↦ 1)
  obtain ⟨m_v, vE, hmv1, hvE_mem, hvE_ne, hvE_ord, hvE_q⟩ :=
    exists_elliptic_func_with_orders D.hE D.hgE D.O D.p D.hOp.symm {D.q}
      (by simp [D.hOq]) (by simp [D.hpq]) 1 (fun _ ↦ 1)
  have huE_p0 : (placeLaurentHom D.hE D.p D.hup uE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.p D.hup huE_ne
      (by have := huE_p D.p (by simp); omega)
  have huE_q0 : (placeLaurentHom D.hE D.q D.huq uE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.q D.huq huE_ne (by omega)
  have hvE_p0 : (placeLaurentHom D.hE D.p D.hup vE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.p D.hup hvE_ne (by omega)
  have hvE_q0 : (placeLaurentHom D.hE D.q D.huq vE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.q D.huq hvE_ne
      (by have := hvE_q D.q (by simp); omega)
  have hu_spec : (fun k : Fin D.g ↦ if k = ⟨i, by omega⟩ then uE else 0) ∈
      chainSpecialSpace D.hE D.O D.hup D.huq D.g m_u := by
    refine ⟨fun k ↦ by dsimp only; split_ifs; exacts [huE_mem, (riemannRochSpace _).zero_mem],
      fun j hj ↦ ?_⟩
    dsimp only; split_ifs <;> simp [huE_p0, huE_q0]
  have hv_spec : (fun k : Fin D.g ↦ if k = ⟨i + 1, hi⟩ then vE else 0) ∈
      chainSpecialSpace D.hE D.O D.hup D.huq D.g m_v := by
    refine ⟨fun k ↦ by dsimp only; split_ifs; exacts [hvE_mem, (riemannRochSpace _).zero_mem],
      fun j hj ↦ ?_⟩
    dsimp only; split_ifs <;> simp [hvE_p0, hvE_q0]
  obtain ⟨u₁, hu₁_mem, hu₁_const⟩ :=
    exists_chainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq le_rfl hmu1 hu_spec
  obtain ⟨v₁, hv₁_mem, hv₁_const⟩ :=
    exists_chainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq le_rfl hmv1 hv_spec
  have hprod_mem : (fun k ↦ u₁ k * v₁ k) ∈
      chainSectionSpace D.hE D.O D.hup D.huq le_rfl D.g (m_u + m_v) :=
    mul_mem_chainSectionSpace D.hE D.O D.hup D.huq le_rfl hu₁_mem hv₁_mem
  have hprod_const0 : ∀ k : Fin D.g, PowerSeries.constantCoeff (u₁ k * v₁ k) = 0 := fun k ↦ by
    rw [map_mul, hu₁_const k, hv₁_const k]
    by_cases h1 : k = ⟨i, by omega⟩
    · have h2 : k ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val (h1.symm.trans h); dsimp at this; omega
      simp [h1]
    · simp [h1]
  obtain ⟨w₁, hw₁_mem, hw₁_eq⟩ :=
    exists_shift_of_constantCoeff_eq_zero D.hE D.O D.hup D.huq le_rfl hprod_mem hprod_const0
  obtain ⟨hu₁_node, hu₁_L, hu₁_R⟩ := hu₁_mem.2 i hi
  obtain ⟨hv₁_node, hv₁_L, hv₁_R⟩ := hv₁_mem.2 i hi
  obtain ⟨hw₁_node, hw₁_L, hw₁_R⟩ := hw₁_mem.2 i hi
  have hu₁_R0 : PowerSeries.constantCoeff (nodeToRight K le_rfl hu₁_node) = 0 := by
    rw [hu₁_R, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hu₁_const ⟨i + 1, hi⟩]
    have hne : (⟨i + 1, hi⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  have hu₁_L1 : (PowerSeries.constantCoeff (nodeToLeft K le_rfl hu₁_node)).coeff 1 ≠ 0 := by
    rw [hu₁_L, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hu₁_const ⟨i, by omega⟩,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hord := order_placeLaurentHom D.hE D.q D.huq huE_ne
    rw [huE_ord, Nat.cast_one] at hord
    have hne : placeLaurentHom D.hE D.q D.huq uE ≠ 0 :=
      fun h0 ↦ huE_ne ((placeLaurentHom D.hE D.q D.huq).injective (h0.trans (map_zero _).symm))
    rw [← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  have hv₁_L0 : PowerSeries.constantCoeff (nodeToLeft K le_rfl hv₁_node) = 0 := by
    rw [hv₁_L, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hv₁_const ⟨i, by omega⟩]
    have hne : (⟨i, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  have hv₁_R1 : (PowerSeries.constantCoeff (nodeToRight K le_rfl hv₁_node)).coeff 1 ≠ 0 := by
    rw [hv₁_R, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hv₁_const ⟨i + 1, hi⟩,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hord := order_placeLaurentHom D.hE D.p D.hup hvE_ne
    rw [hvE_ord, Nat.cast_one] at hord
    have hne : placeLaurentHom D.hE D.p D.hup vE ≠ 0 :=
      fun h0 ↦ hvE_ne ((placeLaurentHom D.hE D.p D.hup).injective (h0.trans (map_zero _).symm))
    rw [← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  obtain ⟨α₁, hα₁_unit, hu₁_fac⟩ := nodeSubring_one_dvd_U hu₁_R0 hu₁_L1
  obtain ⟨β₁, hβ₁_unit, hv₁_fac⟩ := nodeSubring_one_dvd_V hv₁_L0 hv₁_R1
  have hw₁_node_eq : hw₁_node = α₁ * β₁ := by
    have hmul_eq : hu₁_node * hv₁_node = nodeGenT K 1 * hw₁_node := by
      apply injective_nodeToLeft K le_rfl
      rw [map_mul, map_mul, nodeToLeft_nodeGenT, hu₁_L, hv₁_L, hw₁_L, ← map_mul]
      have hk := congrFun hw₁_eq ⟨i, by omega⟩
      change u₁ ⟨i, by omega⟩ * v₁ ⟨i, by omega⟩ =
        PowerSeries.map (algebraMap K E) PowerSeries.X * w₁ ⟨i, by omega⟩ at hk
      rw [hk, map_mul, PowerSeries.map_X, PowerSeries.map_X]
    have hT_fac : nodeGenT K 1 * (α₁ * β₁) = nodeGenT K 1 * hw₁_node := by
      rw [← hmul_eq, hu₁_fac, hv₁_fac]
      have hrel1 : nodeGenU K le_rfl * nodeGenV K le_rfl = nodeGenT K 1 := by
        apply Subtype.ext
        change PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ 1) *
            (PowerSeries.X : PowerSeries (PowerSeries K)) ^ 1 =
          PowerSeries.C (PowerSeries.X : PowerSeries K) * PowerSeries.X
        rw [pow_one, pow_one]
      calc nodeGenT K 1 * (α₁ * β₁) = (nodeGenU K le_rfl * nodeGenV K le_rfl) * (α₁ * β₁) := by
            rw [hrel1]
        _ = (nodeGenU K le_rfl * α₁) * (nodeGenV K le_rfl * β₁) := by ring
    have hL := congrArg (nodeToLeft K le_rfl) hT_fac
    rw [map_mul (nodeToLeft K le_rfl) (nodeGenT K 1),
      map_mul (nodeToLeft K le_rfl) (nodeGenT K 1), nodeToLeft_nodeGenT] at hL
    apply (injective_nodeToLeft K le_rfl (PowerSeries.ext fun n ↦ ?_)).symm
    have hn := congrArg (PowerSeries.coeff (n + 1)) hL
    rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hn
  let uSec : Fin D.g → PowerSeries E := fun k ↦ substUnitPow D.he D.u₀ (u₁ k)
  let vSec : Fin D.g → PowerSeries E := fun k ↦ substUnitPow D.he D.u₀ (v₁ k)
  let wSec0 : Fin D.g → PowerSeries E := fun k ↦ substUnitPow D.he D.u₀ (w₁ k)
  have huSec_mem := pullback_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hu₁_mem
  have hvSec_mem := pullback_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hv₁_mem
  have hwSec0_mem := pullback_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hw₁_mem
  let uA : D.finChart := ⟨D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩, ⟨⟨uSec, ⟨m_u, huSec_mem⟩⟩, rfl⟩⟩
  let vA : D.finChart := ⟨D.toF ⟨vSec, ⟨m_v, hvSec_mem⟩⟩, ⟨⟨vSec, ⟨m_v, hvSec_mem⟩⟩, rfl⟩⟩
  let u0A : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ D.u₀.1),
    ⟨algebraMap (PowerSeries K) _ D.u₀.1, rfl⟩⟩
  let w0A : D.finChart := ⟨D.toF ⟨wSec0, ⟨m_u + m_v, hwSec0_mem⟩⟩,
    ⟨⟨wSec0, ⟨m_u + m_v, hwSec0_mem⟩⟩, rfl⟩⟩
  let wA : D.finChart := u0A * w0A
  let α : nodeSubring K D.e := nodePullback D.he D.u₀ α₁
  let β : nodeSubring K D.e := nodeScalar K D.e D.u₀.1 * nodePullback D.he D.u₀ β₁
  have hα_unit : IsUnit α := hα₁_unit.map (nodePullback D.he D.u₀)
  have hu0_node_unit : IsUnit (nodeScalar K D.e D.u₀.1) :=
    D.u₀.isUnit.map (nodeScalar K D.e)
  have hβ_unit : IsUnit β := hu0_node_unit.mul (hβ₁_unit.map (nodePullback D.he D.u₀))
  have huA_loc : D.nodeLocHom i hi uA = nodeGenU K D.he * α := by
    rw [D.nodeLocHom_pullback i hi hu₁_mem hu₁_L, hu₁_fac, map_mul, nodePullback_nodeGenU]
  have hvA_loc : D.nodeLocHom i hi vA = nodeGenV K D.he * β := by
    rw [D.nodeLocHom_pullback i hi hv₁_mem hv₁_L, hv₁_fac, map_mul, nodePullback_nodeGenV]
    simp only [β]; ring
  have hwA_loc : D.nodeLocHom i hi wA =
      nodeScalar K D.e D.u₀.1 * (α * nodePullback D.he D.u₀ β₁) := by
    rw [map_mul, D.nodeLocHom_powerSeries i hi D.u₀.1, D.nodeLocHom_pullback i hi hw₁_mem hw₁_L,
      hw₁_node_eq, map_mul]
  have hwA_ev : ev wA ≠ 0 := by
    rw [show ev wA = PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.nodeLocHom i hi wA).1)
      from (D.constantCoeff_nodeLocHom i hi wA).symm]
    dsimp only [wA]
    rw [hwA_loc]
    have huw : IsUnit (nodeScalar K D.e D.u₀.1 * (α * nodePullback D.he D.u₀ β₁)) :=
      hu0_node_unit.mul (hα_unit.mul (hβ₁_unit.map (nodePullback D.he D.u₀)))
    have hps_u : IsUnit (nodeScalar K D.e D.u₀.1 * (α * nodePullback D.he D.u₀ β₁)).1 :=
      huw.map (nodeSubring K D.e).subtype
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff] at hps_u
    exact isUnit_iff_ne_zero.mp hps_u
  have hrel : uA * vA = wA * tA ^ D.e := by
    apply Subtype.ext
    change uA.1 * vA.1 = (u0A.1 * w0A.1) * tA.1 ^ D.e
    change D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩ * D.toF ⟨vSec, ⟨m_v, hvSec_mem⟩⟩ =
      (D.toF (algebraMap (PowerSeries K) _ D.u₀.1) * D.toF ⟨wSec0, ⟨m_u + m_v, hwSec0_mem⟩⟩) *
        D.toF (algebraMap (PowerSeries K) _ PowerSeries.X) ^ D.e
    rw [← RingHom.map_mul D.toF, ← RingHom.map_pow D.toF, ← RingHom.map_mul D.toF,
      ← RingHom.map_mul D.toF]
    congr 1; apply Subtype.ext; funext k
    change substUnitPow D.he D.u₀ (u₁ k) * substUnitPow D.he D.u₀ (v₁ k) =
      PowerSeries.map (algebraMap K E) D.u₀.1 * substUnitPow D.he D.u₀ (w₁ k) *
        PowerSeries.map (algebraMap K E) PowerSeries.X ^ D.e
    rw [← map_mul]
    have hk := congrFun hw₁_eq k
    change u₁ k * v₁ k = PowerSeries.map (algebraMap K E) PowerSeries.X * w₁ k at hk
    rw [hk, PowerSeries.map_X, map_mul, substUnitPow_X, map_mul, map_pow, PowerSeries.map_X]
    ring
  refine ⟨uA, vA, wA, α, β, hα_unit, hβ_unit, hwA_ev, hrel, huA_loc, hvA_loc, ?_, ?_⟩
  · exact ⟨m_u, uE, uSec, huSec_mem, huE_mem, huE_ne, by simpa using huE_ord, rfl, fun k ↦ by
      simp [uSec, constantCoeff_substUnitPow, hu₁_const k]⟩
  · exact ⟨m_v, vE, vSec, hvSec_mem, hvE_mem, hvE_ne, by simpa using hvE_ord, rfl, fun k ↦ by
      simp [vSec, constantCoeff_substUnitPow, hv₁_const k]⟩

/-- Chosen left node coordinate `uA ∈ D.finChart` at node `(i, hi)`. -/
noncomputable def nodeCoordU (i : ℕ) (hi : i + 1 < D.g) : D.finChart :=
  Classical.choose (D.exists_node_coords i hi)

/-- Rational node position `nodePos i hi Q ∈ (0, D.e)` of a place `Q` specializing to node
`(i, hi)`, defined as the extended `T`-valuation of `placeResidue Q (nodeCoordU i hi)`. -/
noncomputable def nodePos (i : ℕ) (hi : i + 1 < D.g) (Q : Place (LaurentSeries K) D.F) : ℚ := by
  classical
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField D.isFunctionField
  exact if h : D.xF ∈ placeSpecSubring D.isFunctionField Q then
    laurentExtVal (K := K) (M := Q.ResidueField)
      (placeResidue Q (D.finChart_le_placeSpecSubring h (D.nodeCoordU i hi).2).1)
  else 0

/-- For any place `Q` with `D.spec Q = .node i hi`, `0 < D.nodePos i hi Q < (D.e : ℚ)`. -/
theorem nodePos_bounds {i : ℕ} {hi : i + 1 < D.g} {Q : Place (LaurentSeries K) D.F}
    (hQ : D.spec Q = .node i hi) :
    0 < D.nodePos i hi Q ∧ D.nodePos i hi Q < (D.e : ℚ) := by
  classical
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField D.isFunctionField
  obtain ⟨hx, hres⟩ := D.placeSpecRes_fin_of_spec_node hQ
  have hspec := Classical.choose_spec (D.exists_node_coords i hi)
  let uA : D.finChart := D.nodeCoordU i hi
  obtain ⟨vA, wA, α, β, _, _, hw_ev, hrel, hu_loc, hv_loc, _, _⟩ := hspec
  have hpos_def : D.nodePos i hi Q = laurentExtVal (K := K) (M := Q.ResidueField)
      (placeResidue Q (D.finChart_le_placeSpecSubring hx uA.2).1) := by
    simp only [nodePos, hx, ↓reduceDIte, uA]
  rw [hpos_def]
  have hres_ev : ∀ z : D.finChart,
      placeSpecRes D.isFunctionField Q ⟨z.1, D.finChart_le_placeSpecSubring hx z.2⟩ =
        D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm z := fun z ↦ by
    have hz := hres (D.finPre z)
    have heq : (⟨D.toF (D.finPre z), D.finChart_le_placeSpecSubring hx ⟨D.finPre z, rfl⟩⟩ :
        placeSpecSubring D.isFunctionField Q) = ⟨z.1, D.finChart_le_placeSpecSubring hx z.2⟩ :=
      Subtype.ext (D.toF_finPre z)
    rw [← heq, hz]; rfl
  have hu_ev0 : D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm uA = 0 := by
    rw [← D.constantCoeff_nodeLocHom i hi uA]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (D.nodeLocHom i hi (Classical.choose (D.exists_node_coords i hi))).1) = 0
    rw [hu_loc]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff ((nodeGenU K D.he).1 * α.1)) = 0
    rw [map_mul, map_mul]
    have h0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff (nodeGenU K D.he).1) = 0 := by
      change PowerSeries.constantCoeff (PowerSeries.constantCoeff
        (PowerSeries.C ((PowerSeries.X : PowerSeries K) ^ D.e))) = 0
      rw [PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (by have := D.he; omega)]
    rw [h0, zero_mul]
  have hv_ev0 : D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm vA = 0 := by
    rw [← D.constantCoeff_nodeLocHom i hi vA, hv_loc]
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff ((nodeGenV K D.he).1 * β.1)) = 0
    rw [map_mul, map_mul]
    have h0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff (nodeGenV K D.he).1) = 0 := by
      change PowerSeries.constantCoeff (PowerSeries.constantCoeff
        ((PowerSeries.X : PowerSeries (PowerSeries K)) ^ D.e)) = 0
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by have := D.he; omega), map_zero]
    rw [h0, zero_mul]
  let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
    ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  let rU : Q.ResidueField := placeResidue Q (D.finChart_le_placeSpecSubring hx uA.2).1
  let rV : Q.ResidueField := placeResidue Q (D.finChart_le_placeSpecSubring hx vA.2).1
  let rW : Q.ResidueField := placeResidue Q (D.finChart_le_placeSpecSubring hx wA.2).1
  let rT : Q.ResidueField := placeResidue Q (D.finChart_le_placeSpecSubring hx tA.2).1
  have hrT_eq : rT = algebraMap (LaurentSeries K) Q.ResidueField
      (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) := by
    have h1 : tA.1 = algebraMap (LaurentSeries K) D.F
        (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) :=
      twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ PowerSeries.X
    change IsLocalRing.residue Q.integers ⟨tA.1, _⟩ = _
    have hsub : (⟨tA.1, (D.finChart_le_placeSpecSubring hx tA.2).1⟩ : Q.integers) =
        algebraMap (LaurentSeries K) Q.integers (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) :=
      Subtype.ext h1
    rw [hsub]; rfl
  have hrT_ne : rT ≠ 0 := by
    rw [hrT_eq]
    intro h0
    have h1 := (algebraMap (LaurentSeries K) Q.ResidueField).injective (h0.trans (map_zero _).symm)
    exact PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (h1.trans (map_zero _).symm))
  have hrT_val : laurentExtVal (K := K) (M := Q.ResidueField) rT = 1 := by
    rw [hrT_eq, laurentExtVal_algebraMap]
    exact_mod_cast (by
      have h1 : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X : PowerSeries K)).order = 1 := by
        rw [HahnSeries.ofPowerSeries_X]; exact HahnSeries.order_single one_ne_zero
      exact h1)
  have hrW_ne : rW ≠ 0 := by
    intro h0
    have hres0 : placeSpecRes D.isFunctionField Q
        ⟨wA.1, D.finChart_le_placeSpecSubring hx wA.2⟩ = 0 := by
      rw [show placeSpecRes D.isFunctionField Q ⟨wA.1, D.finChart_le_placeSpecSubring hx wA.2⟩ =
        laurentExtResidue K Q.ResidueField
          ⟨rW, (D.finChart_le_placeSpecSubring hx wA.2).2⟩ from rfl]
      rw [laurentExtResidue_eq_zero_iff]; exact Or.inl h0
    rw [hres_ev wA] at hres0; exact hw_ev hres0
  have hrW_val : laurentExtVal (K := K) (M := Q.ResidueField) rW = 0 := by
    have hnn := (mem_laurentExtValSubring_iff (K := K) (M := Q.ResidueField) rW).mp
      (D.finChart_le_placeSpecSubring hx wA.2).2
    by_contra hne
    have hpos : 0 < laurentExtVal (K := K) (M := Q.ResidueField) rW :=
      lt_of_le_of_ne (hnn.resolve_left hrW_ne) (Ne.symm hne)
    have hres0 : placeSpecRes D.isFunctionField Q
        ⟨wA.1, D.finChart_le_placeSpecSubring hx wA.2⟩ = 0 := by
      rw [show placeSpecRes D.isFunctionField Q ⟨wA.1, D.finChart_le_placeSpecSubring hx wA.2⟩ =
        laurentExtResidue K Q.ResidueField
          ⟨rW, (D.finChart_le_placeSpecSubring hx wA.2).2⟩ from rfl]
      rw [laurentExtResidue_eq_zero_iff]; exact Or.inr hpos
    rw [hres_ev wA] at hres0; exact hw_ev hres0
  have hr_rel : rU * rV = rW * rT ^ D.e := by
    have hrelF : uA.1 * vA.1 = wA.1 * tA.1 ^ D.e := congrArg Subtype.val hrel
    have hsub : (⟨uA.1, (D.finChart_le_placeSpecSubring hx uA.2).1⟩ : Q.integers) *
        ⟨vA.1, (D.finChart_le_placeSpecSubring hx vA.2).1⟩ =
        ⟨wA.1, (D.finChart_le_placeSpecSubring hx wA.2).1⟩ *
          ⟨tA.1, (D.finChart_le_placeSpecSubring hx tA.2).1⟩ ^ D.e :=
      Subtype.ext hrelF
    have h1 := congrArg (IsLocalRing.residue Q.integers) hsub
    rw [map_mul, map_mul, map_pow] at h1
    exact h1
  have hrU_ne : rU ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hr_rel
    exact mul_ne_zero hrW_ne (pow_ne_zero D.e hrT_ne) hr_rel.symm
  have hrV_ne : rV ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hr_rel
    exact mul_ne_zero hrW_ne (pow_ne_zero D.e hrT_ne) hr_rel.symm
  have hrU_pos : 0 < laurentExtVal (K := K) (M := Q.ResidueField) rU := by
    have hres0 : placeSpecRes D.isFunctionField Q
        ⟨uA.1, D.finChart_le_placeSpecSubring hx uA.2⟩ = 0 := by
      rw [hres_ev uA]; exact hu_ev0
    have h1 := (laurentExtResidue_eq_zero_iff (K := K) (M := Q.ResidueField)
      ⟨rU, (D.finChart_le_placeSpecSubring hx uA.2).2⟩).mp hres0
    exact h1.resolve_left hrU_ne
  have hrV_pos : 0 < laurentExtVal (K := K) (M := Q.ResidueField) rV := by
    have hres0 : placeSpecRes D.isFunctionField Q
        ⟨vA.1, D.finChart_le_placeSpecSubring hx vA.2⟩ = 0 := by
      rw [hres_ev vA]; exact hv_ev0
    have h1 := (laurentExtResidue_eq_zero_iff (K := K) (M := Q.ResidueField)
      ⟨rV, (D.finChart_le_placeSpecSubring hx vA.2).2⟩).mp hres0
    exact h1.resolve_left hrV_ne
  have hsum_val : laurentExtVal (K := K) (M := Q.ResidueField) rU +
      laurentExtVal (K := K) (M := Q.ResidueField) rV = (D.e : ℚ) := by
    have hpow_val : ∀ n : ℕ, laurentExtVal (K := K) (M := Q.ResidueField) (rT ^ n) =
        (n : ℚ) * laurentExtVal (K := K) (M := Q.ResidueField) rT := by
      intro n; induction n with
      | zero => simp [laurentExtVal_one]
      | succ n ih =>
        rw [pow_succ, laurentExtVal_mul (pow_ne_zero n hrT_ne) hrT_ne, ih]
        push_cast; ring
    have h1 := congrArg (laurentExtVal (K := K) (M := Q.ResidueField)) hr_rel
    rw [laurentExtVal_mul hrU_ne hrV_ne, laurentExtVal_mul hrW_ne (pow_ne_zero D.e hrT_ne),
      hpow_val D.e, hrW_val, hrT_val] at h1
    linarith
  exact ⟨hrU_pos, by linarith⟩

/-- Local ideal generation at node `(i, hi)`: for every `x ∈ D.finChart` vanishing at node
`(i, hi)`, there exist `c, b0, b1, b2 ∈ D.finChart` with `ev_node c ≠ 0` and
`c * x = b0 * tA + b1 * uA + b2 * vA`. -/
private theorem node_local_gen (i : ℕ) (hi : i + 1 < D.g)
    {m_u m_v : ℕ} {uE vE : E} {uSec vSec : Fin D.g → PowerSeries E}
    (huE_mem : uE ∈ riemannRochSpace
      (((ellipticPoleDegree K * m_u : ℕ) : ℤ) • WeilDivisor.ofPoint D.O))
    (huE_ne : uE ≠ 0) (huE_ord : D.q.ord uE = 1)
    (huSec_mem : uSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m_u)
    (huSec_const : ∀ k : Fin D.g, PowerSeries.constantCoeff (uSec k) =
      if k = ⟨i, by omega⟩ then uE else 0)
    (hvE_mem : vE ∈ riemannRochSpace
      (((ellipticPoleDegree K * m_v : ℕ) : ℤ) • WeilDivisor.ofPoint D.O))
    (hvE_ne : vE ≠ 0) (hvE_ord : D.p.ord vE = 1)
    (hvSec_mem : vSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m_v)
    (hvSec_const : ∀ k : Fin D.g, PowerSeries.constantCoeff (vSec k) =
      if k = ⟨i + 1, hi⟩ then vE else 0)
    (x : D.finChart) (hx0 : D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm x = 0) :
    let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
      ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
    let uA : D.finChart := ⟨D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩, ⟨⟨uSec, ⟨m_u, huSec_mem⟩⟩, rfl⟩⟩
    let vA : D.finChart := ⟨D.toF ⟨vSec, ⟨m_v, hvSec_mem⟩⟩, ⟨⟨vSec, ⟨m_v, hvSec_mem⟩⟩, rfl⟩⟩
    ∃ c b0 b1 b2 : D.finChart,
      D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm c ≠ 0 ∧
      c * x = b0 * tA + b1 * uA + b2 * vA := by
  classical
  dsimp only
  let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
    ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  let uA : D.finChart := ⟨D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩, ⟨⟨uSec, ⟨m_u, huSec_mem⟩⟩, rfl⟩⟩
  let vA : D.finChart := ⟨D.toF ⟨vSec, ⟨m_v, hvSec_mem⟩⟩, ⟨⟨vSec, ⟨m_v, hvSec_mem⟩⟩, rfl⟩⟩
  obtain ⟨mx, hmx⟩ := (D.finPre x).2
  have hcs := constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq D.he D.u₀ hmx
  let xL : E := PowerSeries.constantCoeff ((D.finPre x).1 ⟨i, by omega⟩)
  let xR : E := PowerSeries.constantCoeff ((D.finPre x).1 ⟨i + 1, hi⟩)
  have hxL_reg : xL ∈ D.q.integers :=
    D.constantCoeff_finPre_mem_integers x ⟨i, by omega⟩ D.hOq.symm
  have hxR_reg : xR ∈ D.p.integers :=
    D.constantCoeff_finPre_mem_integers x ⟨i + 1, hi⟩ D.hOp.symm
  have hxL_ev0 : (placeLaurentHom D.hE D.q D.huq xL).coeff 0 = 0 := by
    rw [← placeEval_eq_coeff_zero D.hE D.q D.huq hxL_reg]; exact hx0
  have hxR_ev0 : (placeLaurentHom D.hE D.p D.hup xR).coeff 0 = 0 := by
    rw [← hcs.2 i hi]; exact hxL_ev0
  have hxL_ord : xL = 0 ∨ 1 ≤ D.q.ord xL := by
    by_cases h0 : xL = 0
    · exact Or.inl h0
    · right
      have hnn := D.q.mem_integers_iff_ord_nonneg.mp hxL_reg
      by_contra hlt
      have hord0 : D.q.ord xL = 0 := by omega
      have h1 := order_placeLaurentHom D.hE D.q D.huq h0; rw [hord0] at h1
      have hne : placeLaurentHom D.hE D.q D.huq xL ≠ 0 :=
        fun hz ↦ h0 ((placeLaurentHom D.hE D.q D.huq).injective (hz.trans (map_zero _).symm))
      have hne0 : (placeLaurentHom D.hE D.q D.huq xL).coeff 0 ≠ 0 := by
        rw [← h1]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
      exact hne0 hxL_ev0
  have hxR_ord : xR = 0 ∨ 1 ≤ D.p.ord xR := by
    by_cases h0 : xR = 0
    · exact Or.inl h0
    · right
      have hnn := D.p.mem_integers_iff_ord_nonneg.mp hxR_reg
      by_contra hlt
      have hord0 : D.p.ord xR = 0 := by omega
      have h1 := order_placeLaurentHom D.hE D.p D.hup h0; rw [hord0] at h1
      have hne : placeLaurentHom D.hE D.p D.hup xR ≠ 0 :=
        fun hz ↦ h0 ((placeLaurentHom D.hE D.p D.hup).injective (hz.trans (map_zero _).symm))
      have hne0 : (placeLaurentHom D.hE D.p D.hup xR).coeff 0 ≠ 0 := by
        rw [← h1]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
      exact hne0 hxR_ev0
  let Z_u : Finset (Place K E) := (Place.finite_setOf_ord_neg D.hE uE⁻¹).toFinset
  let S_L : Finset (Place K E) := ((Z_u ∪ {D.p}).erase D.O).erase D.q
  let r_L : Place K E → ℕ := fun R ↦ (R.ord uE).toNat + 1
  obtain ⟨mL, cL0, hmL1, hcL0_mem, hcL0_ne, hcL0_ord, hcL0_S⟩ :=
    exists_elliptic_func_with_orders D.hE D.hgE D.O D.q D.hOq.symm S_L
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
      (Finset.notMem_erase D.q _) 0 r_L
  let Z_v : Finset (Place K E) := (Place.finite_setOf_ord_neg D.hE vE⁻¹).toFinset
  let S_R : Finset (Place K E) := ((Z_v ∪ {D.q}).erase D.O).erase D.p
  let r_R : Place K E → ℕ := fun R ↦ (R.ord vE).toNat + 1
  obtain ⟨mR, cR0, hmR1, hcR0_mem, hcR0_ne, hcR0_ord, hcR0_S⟩ :=
    exists_elliptic_func_with_orders D.hE D.hgE D.O D.p D.hOp.symm S_R
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
      (Finset.notMem_erase D.p _) 0 r_R
  let aL : K := (placeLaurentHom D.hE D.q D.huq cL0).coeff 0
  let aR : K := (placeLaurentHom D.hE D.p D.hup cR0).coeff 0
  have haL_ne : aL ≠ 0 := by
    have h1 := order_placeLaurentHom D.hE D.q D.huq hcL0_ne; rw [hcL0_ord, Nat.cast_zero] at h1
    have hne : placeLaurentHom D.hE D.q D.huq cL0 ≠ 0 :=
      fun hz ↦ hcL0_ne ((placeLaurentHom D.hE D.q D.huq).injective (hz.trans (map_zero _).symm))
    dsimp only [aL]; rw [← h1]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  have haR_ne : aR ≠ 0 := by
    have h1 := order_placeLaurentHom D.hE D.p D.hup hcR0_ne; rw [hcR0_ord, Nat.cast_zero] at h1
    have hne : placeLaurentHom D.hE D.p D.hup cR0 ≠ 0 :=
      fun hz ↦ hcR0_ne ((placeLaurentHom D.hE D.p D.hup).injective (hz.trans (map_zero _).symm))
    dsimp only [aR]; rw [← h1]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  let cL : E := algebraMap K E aL⁻¹ * cL0
  let cR : E := algebraMap K E aR⁻¹ * cR0
  have hcL_ne : cL ≠ 0 := mul_ne_zero (map_ne_zero_of_mem_nonZeroDivisors _
    (algebraMap K E).injective (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero haL_ne))) hcL0_ne
  have hcR_ne : cR ≠ 0 := mul_ne_zero (map_ne_zero_of_mem_nonZeroDivisors _
    (algebraMap K E).injective (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero haR_ne))) hcR0_ne
  have hord_alg : ∀ (Q : Place K E) {c : K}, c ≠ 0 → Q.ord (algebraMap K E c) = 0 := by
    intro Q c hc
    have h1 := Q.mem_integers_iff_ord_nonneg.mp (Q.algebraMap_mem_integers c)
    have h2 := Q.mem_integers_iff_ord_nonneg.mp (Q.algebraMap_mem_integers c⁻¹)
    rw [map_inv₀, Q.ord_inv] at h2; omega
  have hcL_ord_eq : ∀ Q : Place K E, Q.ord cL = Q.ord cL0 := fun Q ↦ by
    have hne : algebraMap K E aL⁻¹ ≠ 0 :=
      mt (fun h ↦ (algebraMap K E).injective (h.trans (map_zero _).symm)) (inv_ne_zero haL_ne)
    simp only [cL]
    rw [Q.ord_mul hne hcL0_ne, hord_alg Q (inv_ne_zero haL_ne), zero_add]
  have hcR_ord_eq : ∀ Q : Place K E, Q.ord cR = Q.ord cR0 := fun Q ↦ by
    have hne : algebraMap K E aR⁻¹ ≠ 0 :=
      mt (fun h ↦ (algebraMap K E).injective (h.trans (map_zero _).symm)) (inv_ne_zero haR_ne)
    simp only [cR]
    rw [Q.ord_mul hne hcR0_ne, hord_alg Q (inv_ne_zero haR_ne), zero_add]
  have hcL_q1 : (placeLaurentHom D.hE D.q D.huq cL).coeff 0 = 1 := by
    simp only [cL, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ haL_ne
  have hcR_p1 : (placeLaurentHom D.hE D.p D.hup cR).coeff 0 = 1 := by
    simp only [cR, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ haR_ne
  have hcL_p0 : (placeLaurentHom D.hE D.p D.hup cL).coeff 0 = 0 := by
    have hmem : D.p ∈ S_L := Finset.mem_erase.mpr
      ⟨D.hpq, Finset.mem_erase.mpr ⟨D.hOp.symm, by simp⟩⟩
    have h1 := hcL0_S D.p hmem; dsimp only [r_L] at h1
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.p D.hup hcL_ne
      (by rw [hcL_ord_eq D.p]; omega)
  have hcR_q0 : (placeLaurentHom D.hE D.q D.huq cR).coeff 0 = 0 := by
    have hmem : D.q ∈ S_R := Finset.mem_erase.mpr
      ⟨D.hpq.symm, Finset.mem_erase.mpr ⟨D.hOq.symm, by simp⟩⟩
    have h1 := hcR0_S D.q hmem; dsimp only [r_R] at h1
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.q D.huq hcR_ne
      (by rw [hcR_ord_eq D.q]; omega)
  let m_c : ℕ := max mL mR
  have hcL_mem : cL ∈ riemannRochSpace
      (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) := by
    have hsub : riemannRochSpace
        (((ellipticPoleDegree K * mL : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) ≤
        riemannRochSpace (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) :=
      riemannRochSpace_mono fun Q ↦ by
        change (((ellipticPoleDegree K * mL : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q ≤
          (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q
        rw [coeff_zsmul_divisor, coeff_zsmul_divisor, coeff_ofPoint_ite]
        split_ifs
        · have : mL ≤ m_c := le_max_left _ _
          have := Nat.mul_le_mul_left (ellipticPoleDegree K) this
          omega
        · simp
    exact hsub (by
      change algebraMap K E aL⁻¹ * cL0 ∈ _
      rw [← Algebra.smul_def]; exact (riemannRochSpace _).smul_mem aL⁻¹ hcL0_mem)
  have hcR_mem : cR ∈ riemannRochSpace
      (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) := by
    have hsub : riemannRochSpace
        (((ellipticPoleDegree K * mR : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) ≤
        riemannRochSpace (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) :=
      riemannRochSpace_mono fun Q ↦ by
        change (((ellipticPoleDegree K * mR : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q ≤
          (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q
        rw [coeff_zsmul_divisor, coeff_zsmul_divisor, coeff_ofPoint_ite]
        split_ifs
        · have : mR ≤ m_c := le_max_right _ _
          have := Nat.mul_le_mul_left (ellipticPoleDegree K) this
          omega
        · simp
    exact hsub (by
      change algebraMap K E aR⁻¹ * cR0 ∈ _
      rw [← Algebra.smul_def]; exact (riemannRochSpace _).smul_mem aR⁻¹ hcR0_mem)
  let c0 : Fin D.g → E := fun k ↦
    if k = ⟨i, by omega⟩ then cL else if k = ⟨i + 1, hi⟩ then cR else 0
  have hc0_spec : c0 ∈ chainSpecialSpace D.hE D.O D.hup D.huq D.g m_c := by
    refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [c0]; split_ifs; exacts [hcL_mem, hcR_mem, (riemannRochSpace _).zero_mem]
    · dsimp only [c0]
      by_cases hji : j = i
      · subst hji
        have h2 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨j, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [h2, ↓reduceIte, hcL_q1, hcR_p1]
      · by_cases hji1 : j = i + 1
        · subst hji1
          have h1 : (⟨i + 1, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨i + 1 + 1, hj⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h3 : (⟨i + 1 + 1, hj⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [h1, h2, h3, ↓reduceIte, map_zero, HahnSeries.coeff_zero, hcR_q0]
        · by_cases hj1i : j + 1 = i
          · have h1 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h2 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h3 : (⟨j + 1, hj⟩ : Fin D.g) = ⟨i, by omega⟩ := Fin.ext hj1i
            simp only [h1, h2, h3, ↓reduceIte, map_zero, HahnSeries.coeff_zero, hcL_p0]
          · have h1 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ hji (congrArg Fin.val h)
            have h2 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ hji1 (congrArg Fin.val h)
            have h3 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ hj1i (congrArg Fin.val h)
            have h4 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ hji (by
              have := congrArg Fin.val h; dsimp at this; omega)
            simp [h1, h2, h3, h4]
  obtain ⟨cSec, hcSec_mem, hcSec_const⟩ :=
    exists_twistedChainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
      (le_trans hmL1 (le_max_left _ _)) hc0_spec
  let b1E : E := cL * xL * uE⁻¹
  let b2E : E := cR * xR * vE⁻¹
  have hO_le : ∀ {m : ℕ} {f : E} {P : Place K E},
      f ∈ riemannRochSpace (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) →
      f ≠ 0 → P.ord f = 1 → D.O.ord f ≤ 0 := by
    intro m f P hf hf_ne hPf
    by_contra hpos
    have hmem : f ∈ riemannRochSpace (-WeilDivisor.ofPoint P) := by
      rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]; intro R
      rw [WeilDivisor.coeff_neg, neg_neg, coeff_ofPoint_ite]
      by_cases hRP : R = P
      · subst hRP; simp [hPf]
      · simp only [hRP, ↓reduceIte]
        by_cases hRO : R = D.O
        · subst hRO; omega
        · have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hf R
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at h1
          simp only [hRO, ↓reduceIte, mul_zero, neg_zero] at h1; exact h1
    have hdeg : Divisor.degree (-WeilDivisor.ofPoint P) < 0 := by
      rw [map_neg, Divisor.degree_ofPoint]
      have h1 : (P.degree : ℤ) = 1 := by
        exact_mod_cast P.degree_eq_one_of_isAlgClosed_of_isFunctionField D.hE
      omega
    have hbot := riemannRochSpace_eq_bot_of_degree_neg D.hE hdeg
    rw [hbot] at hmem; exact hf_ne ((Submodule.mem_bot K).mp hmem)
  have hO_uE := hO_le huE_mem huE_ne huE_ord
  have hO_vE := hO_le hvE_mem hvE_ne hvE_ord
  have hb1E_mem : b1E ∈ riemannRochSpace
      (((ellipticPoleDegree K * (m_c + mx + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) := by
    by_cases hb0 : b1E = 0
    · exact hb0 ▸ (riemannRochSpace _).zero_mem
    · have hxL_ne : xL ≠ 0 := fun hz ↦ hb0 (by simp [b1E, hz])
      rw [mem_riemannRochSpace_iff_neg_le_ord hb0]; intro Q
      rw [coeff_zsmul_divisor, coeff_ofPoint_ite]
      have hord : Q.ord b1E = Q.ord cL + Q.ord xL - Q.ord uE := by
        simp only [b1E]
        rw [Q.ord_mul (mul_ne_zero hcL_ne hxL_ne) (inv_ne_zero huE_ne),
          Q.ord_mul hcL_ne hxL_ne, Q.ord_inv]; ring
      rw [hord]
      by_cases hQO : Q = D.O
      · subst hQO; simp only [↓reduceIte, mul_one]
        have h1 := (mem_riemannRochSpace_iff_neg_le_ord hcL_ne).mp hcL_mem D.O
        have h2 := (mem_riemannRochSpace_iff_neg_le_ord hxL_ne).mp (hcs.1 ⟨i, by omega⟩) D.O
        simp only [coeff_zsmul_divisor, coeff_ofPoint_ite, ↓reduceIte, mul_one] at h1 h2
        have hd0 : 0 ≤ (ellipticPoleDegree K : ℤ) := by
          have := four_le_ellipticPoleDegree K; omega
        push_cast at h1 h2 ⊢; nlinarith
      · simp only [hQO, ↓reduceIte, mul_zero, neg_zero]
        have hc_nn : 0 ≤ Q.ord cL := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hcL_ne).mp hcL_mem Q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have hx_nn : 0 ≤ Q.ord xL := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hxL_ne).mp (hcs.1 ⟨i, by omega⟩) Q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        by_cases hQq : Q = D.q
        · subst hQq; have := hxL_ord.resolve_left hxL_ne; omega
        · by_cases hu_pos : 0 < Q.ord uE
          · have hmem : Q ∈ S_L := Finset.mem_erase.mpr
              ⟨hQq, Finset.mem_erase.mpr ⟨hQO, Finset.mem_union_left _
                (by rw [Set.Finite.mem_toFinset]; change Q.ord uE⁻¹ < 0; rw [Q.ord_inv]; omega)⟩⟩
            have h1 := hcL0_S Q hmem; dsimp only [r_L] at h1; rw [hcL_ord_eq Q]; omega
          · omega
  have hb2E_mem : b2E ∈ riemannRochSpace
      (((ellipticPoleDegree K * (m_c + mx + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) := by
    by_cases hb0 : b2E = 0
    · exact hb0 ▸ (riemannRochSpace _).zero_mem
    · have hxR_ne : xR ≠ 0 := fun hz ↦ hb0 (by simp [b2E, hz])
      rw [mem_riemannRochSpace_iff_neg_le_ord hb0]; intro Q
      rw [coeff_zsmul_divisor, coeff_ofPoint_ite]
      have hord : Q.ord b2E = Q.ord cR + Q.ord xR - Q.ord vE := by
        simp only [b2E]
        rw [Q.ord_mul (mul_ne_zero hcR_ne hxR_ne) (inv_ne_zero hvE_ne),
          Q.ord_mul hcR_ne hxR_ne, Q.ord_inv]; ring
      rw [hord]
      by_cases hQO : Q = D.O
      · subst hQO; simp only [↓reduceIte, mul_one]
        have h1 := (mem_riemannRochSpace_iff_neg_le_ord hcR_ne).mp hcR_mem D.O
        have h2 := (mem_riemannRochSpace_iff_neg_le_ord hxR_ne).mp (hcs.1 ⟨i + 1, hi⟩) D.O
        simp only [coeff_zsmul_divisor, coeff_ofPoint_ite, ↓reduceIte, mul_one] at h1 h2
        have hd0 : 0 ≤ (ellipticPoleDegree K : ℤ) := by
          have := four_le_ellipticPoleDegree K; omega
        push_cast at h1 h2 ⊢; nlinarith
      · simp only [hQO, ↓reduceIte, mul_zero, neg_zero]
        have hc_nn : 0 ≤ Q.ord cR := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hcR_ne).mp hcR_mem Q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have hx_nn : 0 ≤ Q.ord xR := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hxR_ne).mp (hcs.1 ⟨i + 1, hi⟩) Q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        by_cases hQp : Q = D.p
        · subst hQp; have := hxR_ord.resolve_left hxR_ne; omega
        · by_cases hv_pos : 0 < Q.ord vE
          · have hmem : Q ∈ S_R := Finset.mem_erase.mpr
              ⟨hQp, Finset.mem_erase.mpr ⟨hQO, Finset.mem_union_left _
                (by rw [Set.Finite.mem_toFinset]; change Q.ord vE⁻¹ < 0; rw [Q.ord_inv]; omega)⟩⟩
            have h1 := hcR0_S Q hmem; dsimp only [r_R] at h1; rw [hcR_ord_eq Q]; omega
          · omega
  have hb1E_p0 : (placeLaurentHom D.hE D.p D.hup b1E).coeff 0 = 0 := by
    by_cases hb0 : b1E = 0
    · simp [hb0]
    · have hxL_ne : xL ≠ 0 := fun hz ↦ hb0 (by simp [b1E, hz])
      have hord : D.p.ord b1E = D.p.ord cL + D.p.ord xL - D.p.ord uE := by
        simp only [b1E]
        rw [D.p.ord_mul (mul_ne_zero hcL_ne hxL_ne) (inv_ne_zero huE_ne),
          D.p.ord_mul hcL_ne hxL_ne, D.p.ord_inv]; ring
      have hx_nn : 0 ≤ D.p.ord xL := by
        have := (mem_riemannRochSpace_iff_neg_le_ord hxL_ne).mp (hcs.1 ⟨i, by omega⟩) D.p
        rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
        simp only [D.hOp.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
      have hmem : D.p ∈ S_L := Finset.mem_erase.mpr
        ⟨D.hpq, Finset.mem_erase.mpr ⟨D.hOp.symm, by simp⟩⟩
      have h1 := hcL0_S D.p hmem; dsimp only [r_L] at h1
      exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.p D.hup hb0
        (by rw [hord, hcL_ord_eq D.p]; omega)
  have hb2E_q0 : (placeLaurentHom D.hE D.q D.huq b2E).coeff 0 = 0 := by
    by_cases hb0 : b2E = 0
    · simp [hb0]
    · have hxR_ne : xR ≠ 0 := fun hz ↦ hb0 (by simp [b2E, hz])
      have hord : D.q.ord b2E = D.q.ord cR + D.q.ord xR - D.q.ord vE := by
        simp only [b2E]
        rw [D.q.ord_mul (mul_ne_zero hcR_ne hxR_ne) (inv_ne_zero hvE_ne),
          D.q.ord_mul hcR_ne hxR_ne, D.q.ord_inv]; ring
      have hx_nn : 0 ≤ D.q.ord xR := by
        have := (mem_riemannRochSpace_iff_neg_le_ord hxR_ne).mp (hcs.1 ⟨i + 1, hi⟩) D.q
        rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
        simp only [D.hOq.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
      have hmem : D.q ∈ S_R := Finset.mem_erase.mpr
        ⟨D.hpq.symm, Finset.mem_erase.mpr ⟨D.hOq.symm, by simp⟩⟩
      have h1 := hcR0_S D.q hmem; dsimp only [r_R] at h1
      exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.q D.huq hb0
        (by rw [hord, hcR_ord_eq D.q]; omega)
  let c_b1 : K := (placeLaurentHom D.hE D.q D.huq b1E).coeff 0
  let c_b2 : K := (placeLaurentHom D.hE D.p D.hup b2E).coeff 0
  let b1_spec : Fin D.g → E := fun k ↦
    if k = ⟨i, by omega⟩ then b1E else if k = ⟨i + 1, hi⟩ then algebraMap K E c_b1 * cR else 0
  let b2_spec : Fin D.g → E := fun k ↦
    if k = ⟨i, by omega⟩ then algebraMap K E c_b2 * cL else if k = ⟨i + 1, hi⟩ then b2E else 0
  have hb1_mem : b1_spec ∈ chainSpecialSpace D.hE D.O D.hup D.huq D.g (m_c + mx + 1) := by
    have hcR_sub : cR ∈ riemannRochSpace (((ellipticPoleDegree K * (m_c + mx + 1) : ℕ) : ℤ) •
        WeilDivisor.ofPoint D.O) :=
      riemannRochSpace_mono (fun Q ↦ by
        change (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q ≤
          (((ellipticPoleDegree K * (m_c + mx + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q
        rw [coeff_zsmul_divisor, coeff_zsmul_divisor, coeff_ofPoint_ite]
        split_ifs
        · have := Nat.mul_le_mul_left (ellipticPoleDegree K) (show m_c ≤ m_c + mx + 1 by omega)
          omega
        · simp) hcR_mem
    refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [b1_spec]; split_ifs
      · exact hb1E_mem
      · rw [← Algebra.smul_def]; exact (riemannRochSpace _).smul_mem c_b1 hcR_sub
      · exact (riemannRochSpace _).zero_mem
    · dsimp only [b1_spec]
      by_cases hji : j = i
      · subst hji
        have h2 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨j, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [↓reduceIte, h2, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply',
          PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul,
          HahnSeries.coeff_smul, smul_eq_mul, hcR_p1, mul_one, c_b1]
      · by_cases hji1 : j = i + 1
        · subst hji1
          have h1 : (⟨i + 1, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨i + 1 + 1, hj⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h3 : (⟨i + 1 + 1, hj⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [h1, h2, h3, ↓reduceIte, map_zero, HahnSeries.coeff_zero, map_mul,
            AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
            HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
            smul_eq_mul, hcR_q0, mul_zero]
        · by_cases hj1i : j + 1 = i
          · have h1 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h2 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h3 : (⟨j + 1, hj⟩ : Fin D.g) = ⟨i, by omega⟩ := Fin.ext hj1i
            simp only [h1, h2, h3, ↓reduceIte, map_zero, HahnSeries.coeff_zero, hb1E_p0]
          · have h1 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ hji (congrArg Fin.val h)
            have h2 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ hji1 (congrArg Fin.val h)
            have h3 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ hj1i (congrArg Fin.val h)
            have h4 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ hji (by
              have := congrArg Fin.val h; dsimp at this; omega)
            simp [h1, h2, h3, h4]
  have hb2_mem : b2_spec ∈ chainSpecialSpace D.hE D.O D.hup D.huq D.g (m_c + mx + 1) := by
    have hcL_sub : cL ∈ riemannRochSpace (((ellipticPoleDegree K * (m_c + mx + 1) : ℕ) : ℤ) •
        WeilDivisor.ofPoint D.O) :=
      riemannRochSpace_mono (fun Q ↦ by
        change (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q ≤
          (((ellipticPoleDegree K * (m_c + mx + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint D.O).coeff Q
        rw [coeff_zsmul_divisor, coeff_zsmul_divisor, coeff_ofPoint_ite]
        split_ifs
        · have := Nat.mul_le_mul_left (ellipticPoleDegree K) (show m_c ≤ m_c + mx + 1 by omega)
          omega
        · simp) hcL_mem
    refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [b2_spec]; split_ifs
      · rw [← Algebra.smul_def]; exact (riemannRochSpace _).smul_mem c_b2 hcL_sub
      · exact hb2E_mem
      · exact (riemannRochSpace _).zero_mem
    · dsimp only [b2_spec]
      by_cases hji : j = i
      · subst hji
        have h2 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨j, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [↓reduceIte, h2, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply',
          PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul,
          HahnSeries.coeff_smul, smul_eq_mul, hcL_q1, mul_one, c_b2]
      · by_cases hji1 : j = i + 1
        · subst hji1
          have h1 : (⟨i + 1, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨i + 1 + 1, hj⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h3 : (⟨i + 1 + 1, hj⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [h1, h2, h3, ↓reduceIte, map_zero, HahnSeries.coeff_zero, hb2E_q0]
        · by_cases hj1i : j + 1 = i
          · have h1 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h2 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h3 : (⟨j + 1, hj⟩ : Fin D.g) = ⟨i, by omega⟩ := Fin.ext hj1i
            simp only [h1, h2, h3, ↓reduceIte, map_zero, HahnSeries.coeff_zero, map_mul,
              AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
              HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
              smul_eq_mul, hcL_p0, mul_zero]
          · have h1 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ hji (congrArg Fin.val h)
            have h2 : (⟨j, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ hji1 (congrArg Fin.val h)
            have h3 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨i, by omega⟩ := fun h ↦ hj1i (congrArg Fin.val h)
            have h4 : (⟨j + 1, hj⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ hji (by
              have := congrArg Fin.val h; dsimp at this; omega)
            simp [h1, h2, h3, h4]
  obtain ⟨b1Sec, hb1Sec_mem, hb1Sec_const⟩ :=
    exists_twistedChainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
      (by omega) hb1_mem
  obtain ⟨b2Sec, hb2Sec_mem, hb2Sec_const⟩ :=
    exists_twistedChainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
      (by omega) hb2_mem
  let M : ℕ := m_c + mx + 1 + max m_u m_v
  let diffSec : Fin D.g → PowerSeries E :=
    fun k ↦ cSec k * (D.finPre x).1 k - b1Sec k * uSec k - b2Sec k * vSec k
  have hdiff_mem : diffSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g M := by
    have h0 := twistedChainSectionSpace_mono D.hE D.O D.hup D.huq D.he D.u₀
      (show m_c + mx ≤ M by omega)
      (mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hcSec_mem hmx)
    have h1 := twistedChainSectionSpace_mono D.hE D.O D.hup D.huq D.he D.u₀
      (show m_c + mx + 1 + m_u ≤ M by omega)
      (mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hb1Sec_mem huSec_mem)
    have h2 := twistedChainSectionSpace_mono D.hE D.O D.hup D.huq D.he D.u₀
      (show m_c + mx + 1 + m_v ≤ M by omega)
      (mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hb2Sec_mem hvSec_mem)
    exact (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g M).sub_mem
      ((twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g M).sub_mem h0 h1) h2
  have hdiff_const0 : ∀ k : Fin D.g, PowerSeries.constantCoeff (diffSec k) = 0 := fun k ↦ by
    simp only [diffSec, map_sub, map_mul, hcSec_const k, hb1Sec_const k, hb2Sec_const k,
      huSec_const k, hvSec_const k, c0, b1_spec, b2_spec]
    by_cases h1 : k = ⟨i, by omega⟩
    · subst h1
      have h2 : (⟨i, by omega⟩ : Fin D.g) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [↓reduceIte, h2, mul_zero, sub_zero, b1E, xL]
      rw [mul_assoc (cL * _), inv_mul_cancel₀ huE_ne, mul_one, sub_self]
    · by_cases h2 : k = ⟨i + 1, hi⟩
      · subst h2
        simp only [h1, ↓reduceIte, mul_zero, sub_zero, b2E, xR]
        rw [mul_assoc (cR * _), inv_mul_cancel₀ hvE_ne, mul_one, sub_self]
      · simp [h1, h2]
  obtain ⟨b0Sec, hb0Sec_mem, hb0Sec_eq⟩ :=
    exists_shift_of_constantCoeff_eq_zero_twisted D.hE D.O D.hup D.huq D.he D.u₀ hdiff_mem
      hdiff_const0
  let cA : D.finChart := ⟨D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩, ⟨⟨cSec, ⟨m_c, hcSec_mem⟩⟩, rfl⟩⟩
  let b0A : D.finChart := ⟨D.toF ⟨b0Sec, ⟨M, hb0Sec_mem⟩⟩, ⟨⟨b0Sec, ⟨M, hb0Sec_mem⟩⟩, rfl⟩⟩
  let b1A : D.finChart := ⟨D.toF ⟨b1Sec, ⟨m_c + mx + 1, hb1Sec_mem⟩⟩,
    ⟨⟨b1Sec, ⟨m_c + mx + 1, hb1Sec_mem⟩⟩, rfl⟩⟩
  let b2A : D.finChart := ⟨D.toF ⟨b2Sec, ⟨m_c + mx + 1, hb2Sec_mem⟩⟩,
    ⟨⟨b2Sec, ⟨m_c + mx + 1, hb2Sec_mem⟩⟩, rfl⟩⟩
  refine ⟨cA, b0A, b1A, b2A, ?_, ?_⟩
  · have hcA_ev : D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm cA = 1 := by
      have h1 := D.smoothFinEv_toF ⟨i, by omega⟩ D.q D.hOq.symm ⟨cSec, ⟨m_c, hcSec_mem⟩⟩
      rw [hcSec_const ⟨i, by omega⟩] at h1
      simp only [c0, ↓reduceIte] at h1
      have hcL_reg : cL ∈ D.q.integers :=
        mem_ellipticAffRing_of_mem_riemannRochSpace D.O hcL_mem D.q D.hOq.symm
      rw [h1, placeEval_eq_coeff_zero D.hE D.q D.huq hcL_reg, hcL_q1]
    rw [hcA_ev]; exact one_ne_zero
  · apply Subtype.ext
    have hx_eq : x.1 = D.toF (D.finPre x) := (D.toF_finPre x).symm
    change cA.1 * x.1 = b0A.1 * tA.1 + b1A.1 * uA.1 + b2A.1 * vA.1
    rw [hx_eq]
    change D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * D.toF (D.finPre x) =
      D.toF ⟨b0Sec, ⟨M, hb0Sec_mem⟩⟩ * D.toF (algebraMap (PowerSeries K) _ PowerSeries.X) +
      D.toF ⟨b1Sec, ⟨m_c + mx + 1, hb1Sec_mem⟩⟩ * D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩ +
      D.toF ⟨b2Sec, ⟨m_c + mx + 1, hb2Sec_mem⟩⟩ * D.toF ⟨vSec, ⟨m_v, hvSec_mem⟩⟩
    rw [← RingHom.map_mul D.toF, ← RingHom.map_mul D.toF, ← RingHom.map_mul D.toF,
      ← RingHom.map_mul D.toF, ← RingHom.map_add D.toF, ← RingHom.map_add D.toF]
    congr 1; apply Subtype.ext; funext k
    have hk := congrFun hb0Sec_eq k
    change cSec k * (D.finPre x).1 k - b1Sec k * uSec k - b2Sec k * vSec k =
      PowerSeries.map (algebraMap K E) PowerSeries.X * b0Sec k at hk
    change cSec k * (D.finPre x).1 k =
      b0Sec k * PowerSeries.map (algebraMap K E) PowerSeries.X +
        b1Sec k * uSec k + b2Sec k * vSec k
    rw [mul_comm (b0Sec k), ← hk]; ring

/-- **Node Krull divisibility**: at every node `(i, hi : i + 1 < D.g)` of a twisted elliptic
chain, formal divisibility in `nodeSubring K D.e` descends to the local ring of `D.finChart` at
`ker (D.smoothFinEv ⟨i, _⟩ D.q D.hOq.symm)`. -/
theorem node_krull_div (i : ℕ) (hi : i + 1 < D.g)
    {a s : D.finChart} {qhat : nodeSubring K D.e}
    (hdiv : D.nodeLocHom i hi a = qhat * D.nodeLocHom i hi s) :
    ∃ b c : D.finChart, D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm c ≠ 0 ∧ c * a = b * s := by
  have : IsNoetherianRing D.finChart := D.isNoetherianRing_finChart
  let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
    ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  let ev := D.smoothFinEv ⟨i, by omega⟩ D.q D.hOq.symm
  obtain ⟨uA, vA, wA, α, β, hα, hβ, hw_ev, hrel, hu_loc, hv_loc,
    ⟨m_u, uE, uSec, huSec_mem, huE_mem, huE_ne, huE_ord, huA_eq, huSec_const⟩,
    ⟨m_v, vE, vSec, hvSec_mem, hvE_mem, hvE_ne, hvE_ord, hvA_eq, hvSec_const⟩⟩ :=
    D.exists_node_coords i hi
  have htA : D.nodeLocHom i hi tA = nodeGenT K D.e := by
    rw [D.nodeLocHom_powerSeries i hi PowerSeries.X, nodeScalar_X]
  have hconst : ∀ c : K, ∃ a : D.finChart,
      (D.nodeLocHom i hi a).1 = PowerSeries.C (PowerSeries.C c) := fun c ↦
    ⟨⟨D.toF (algebraMap (PowerSeries K) _ (PowerSeries.C c)),
      ⟨algebraMap (PowerSeries K) _ (PowerSeries.C c), rfl⟩⟩, by
      rw [D.nodeLocHom_powerSeries i hi (PowerSeries.C c)]
      ext b a
      simp only [nodeScalar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_C, PowerSeries.coeff_C]
      by_cases hb : b = 0
      · subst hb; by_cases ha : a = 0 <;> simp [ha, PowerSeries.coeff_C]
      · by_cases hab : a = b
        · subst hab; simp [hb]
        · simp [hb, hab]⟩
  have hgen : ∀ x : D.finChart, ev x = 0 →
      ∃ c b0 b1 b2 : D.finChart, ev c ≠ 0 ∧ c * x = b0 * tA + b1 * uA + b2 * vA := by
    intro x hx0
    have h1 := D.node_local_gen i hi huE_mem huE_ne huE_ord huSec_mem huSec_const
      hvE_mem hvE_ne hvE_ord hvSec_mem hvSec_const x hx0
    obtain ⟨c, b0, b1, b2, hc, heq⟩ := h1
    refine ⟨c, b0, b1, b2, hc, ?_⟩
    have huA_sub : (⟨D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩, ⟨⟨uSec, ⟨m_u, huSec_mem⟩⟩, rfl⟩⟩ :
        D.finChart) = uA := Subtype.ext huA_eq.symm
    have hvA_sub : (⟨D.toF ⟨vSec, ⟨m_v, hvSec_mem⟩⟩, ⟨⟨vSec, ⟨m_v, hvSec_mem⟩⟩, rfl⟩⟩ :
        D.finChart) = vA := Subtype.ext hvA_eq.symm
    rwa [huA_sub, hvA_sub] at heq
  exact node_krull_div_abstract D.he ev (D.nodeLocHom i hi) (D.constantCoeff_nodeLocHom i hi)
    hconst hw_ev hrel htA hα hβ hu_loc hv_loc hgen hdiv

end NodeChart

end TwistedChainSpec

end AlgebraicGeometry
