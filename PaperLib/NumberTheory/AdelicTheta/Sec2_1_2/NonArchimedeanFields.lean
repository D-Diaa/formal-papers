module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel

import Mathlib.Data.Finset.Max

/-!
# Nonarchimedean Local Fields and Rapid-Decay Unit Spaces

This module develops the nonarchimedean local-field structures for Schwartz--Bruhat spaces and
their unit-group representations:

1. Over any nonarchimedean local field $K$, the fractional valuation balls
   `TauCeti.valuationBallAddSubgroup K n` ($n \in \mathbb{Z}$) form a countable compact-open
   neighborhood basis of $0$ with finite successive quotients, exhausting $K$, and every
   $f \in C_c^\infty(K)$ is supported on some ball and invariant under a smaller ball. The compact
   open unit group $\mathcal{O}_K^\times = U(K, 0)$ acts on $C_c^\infty(K)$ by left multiplicative
   translation (`unitMulRep K`) with open stabilizers containing $U(K, k)$.
2. Rapid-decay sequences $\mathcal{S}(\mathbb{Z})$ (`rapidDecayZSubmodule`) and rapid-decay
   smooth functions $\mathcal{S}(K^\times)$ (`unitsSchwartzSubmodule K`) are defined canonically
   without choosing a uniformizer, yielding the inclusion
   $C_c^\infty(K^\times) < \mathcal{S}(K^\times)$ (strict containment, witnessed by the Gaussian
   $x \mapsto \exp(-v_K(x)^2)$) and the linear equivalence
   $\mathcal{S}(\mathbb{Z}) \simeq_{\mathbb{C}} \mathcal{S}(K^\times)^{\mathcal{O}_K^\times}$
   (`rapidDecayZEquivUnitInvariantUnitsSchwartz K`).
3. A concrete witness on $\mathbb{Q}_2$ (`localSchwartz_units_lt_unitsSchwartz_padic_two`).

## Main declarations

* `AdelicTheta.isOpen_valuationBallAddSubgroup`, `AdelicTheta.isCompact_valuationBallAddSubgroup`,
  `AdelicTheta.valuationBallAddSubgroup_antitone`,
  `AdelicTheta.exists_mem_valuationBallAddSubgroup`,
  `AdelicTheta.hasBasis_nhds_zero_valuationBallAddSubgroup`,
  `AdelicTheta.finite_quotient_valuationBallAddSubgroup`,
  `AdelicTheta.exists_valuationBall_support_and_invariance`: countable compact-open neighborhood
  basis, exhaustion, finite quotients, and support/invariance on `TauCeti.localSchwartz K`.
* `AdelicTheta.mul_mem_valuationBallAddSubgroup_of_unitFiltration_zero`,
  `AdelicTheta.sub_one_mem_valuationBall_of_mem_unitFiltration`,
  `AdelicTheta.unitMulRep`, `AdelicTheta.exists_unitFiltration_stabilizes_localSchwartz`,
  `AdelicTheta.isOpen_stabilizer_unitMulRep`: left multiplicative action of $\mathcal{O}_K^\times$
  on `TauCeti.localSchwartz K` with open stabilizers.
* `AdelicTheta.IsRapidDecayZ`, `AdelicTheta.rapidDecayZSubmodule`,
  `AdelicTheta.unitsSchwartzSubmodule`, `AdelicTheta.localSchwartz_units_le_unitsSchwartz`,
  `AdelicTheta.unitInvariantUnitsSchwartz`,
  `AdelicTheta.rapidDecayZEquivUnitInvariantUnitsSchwartz`,
  `AdelicTheta.localSchwartz_units_lt_unitsSchwartz`: canonical rapid-decay spaces on
  $\mathbb{Z}$ and $K^\times$, invariant isomorphism, and strict inclusion
  $C_c^\infty(K^\times) < \mathcal{S}(K^\times)$.
* `AdelicTheta.localSchwartz_units_lt_unitsSchwartz_padic_two`: concrete strict-inclusion witness
  on $\mathbb{Q}_2$.
-/

@[expose] public section

open Filter Set Topology ValuativeRel
open scoped Pointwise WithZero

namespace AdelicTheta

/-! ### 1. Compact-Open Basis and Unit Action on Local Fields -/

section LocalFieldCompactOpen

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every fractional valuation ball `TauCeti.valuationBallAddSubgroup K n` is open in `K`. -/
theorem isOpen_valuationBallAddSubgroup (n : ℤ) :
    IsOpen (TauCeti.valuationBallAddSubgroup K n : Set K) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBallAddSubgroup_def, TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

/-- Every fractional valuation ball `TauCeti.valuationBallAddSubgroup K n` is compact in `K`. -/
theorem isCompact_valuationBallAddSubgroup (n : ℤ) :
    IsCompact (TauCeti.valuationBallAddSubgroup K n : Set K) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBallAddSubgroup_def, TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

/-- The fractional valuation balls `TauCeti.valuationBallAddSubgroup K` are antitone in `n : ℤ`. -/
theorem valuationBallAddSubgroup_antitone : Antitone (TauCeti.valuationBallAddSubgroup K) := by
  intro m n hmn x hx
  rw [TauCeti.mem_valuationBallAddSubgroup_iff, TauCeti.mem_valuationBall_iff] at hx ⊢
  exact hx.imp id fun h ↦ (WithZero.exp_le_exp.mpr hmn).trans h

/-- The fractional valuation balls exhaust `K`. -/
theorem exists_mem_valuationBallAddSubgroup (x : K) :
    ∃ n : ℤ, x ∈ TauCeti.valuationBallAddSubgroup K n := by
  obtain ⟨n, hn⟩ := TauCeti.exists_mem_localLatticeBox (F := K) (fun _ : Fin 1 ↦ x)
  exact ⟨n, TauCeti.mem_valuationBallAddSubgroup_iff.mpr
    (TauCeti.mem_localLatticeBox_iff.mp hn 0)⟩

/-- The fractional valuation balls `TauCeti.valuationBallAddSubgroup K n` ($n \in \mathbb{Z}$)
form a countable neighborhood basis of $0 \in K$. -/
theorem hasBasis_nhds_zero_valuationBallAddSubgroup :
    (𝓝 (0 : K)).HasBasis (fun _ : ℤ ↦ True)
      (fun n ↦ (TauCeti.valuationBallAddSubgroup K n : Set K)) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩⟩
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp hU
    obtain ⟨k, hk⟩ :=
      exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation K) hϖ) γ
    refine ⟨(k : ℤ), trivial, fun x hx ↦ hγ ?_⟩
    rw [SetLike.mem_coe, TauCeti.mem_valuationBallAddSubgroup_iff,
      ← TauCeti.image_maximalIdeal_pow_eq_valuationBall k] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ((hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) k).le hy).trans_lt hk
  · exact mem_of_superset ((isOpen_valuationBallAddSubgroup n).mem_nhds (zero_mem _)) hn

private lemma finite_quotient_valuationBallAddSubgroup_zero_nat (k : ℕ) :
    Finite (TauCeti.valuationBallAddSubgroup K 0 ⧸
      (TauCeti.valuationBallAddSubgroup K (k : ℤ)).addSubgroupOf
        (TauCeti.valuationBallAddSubgroup K 0)) := by
  have _ : CompactSpace (TauCeti.valuationBallAddSubgroup K 0) :=
    isCompact_iff_compactSpace.mp (isCompact_valuationBallAddSubgroup 0)
  have hopen : IsOpen (((TauCeti.valuationBallAddSubgroup K (k : ℤ)).addSubgroupOf
      (TauCeti.valuationBallAddSubgroup K 0) :
        AddSubgroup (TauCeti.valuationBallAddSubgroup K 0)) :
      Set (TauCeti.valuationBallAddSubgroup K 0)) :=
    (isOpen_valuationBallAddSubgroup (K := K) k).preimage continuous_subtype_val
  have _ : DiscreteTopology (TauCeti.valuationBallAddSubgroup K 0 ⧸
      (TauCeti.valuationBallAddSubgroup K (k : ℤ)).addSubgroupOf
        (TauCeti.valuationBallAddSubgroup K 0)) :=
    QuotientAddGroup.discreteTopology hopen
  exact Finite.of_finite_univ isCompact_univ.finite_of_discrete

private lemma mul_zpow_mem_valuationBallAddSubgroup_iff {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (m r : ℤ) (x : K) :
    ((ϖ ^ m : Kˣ) : K) * x ∈ TauCeti.valuationBallAddSubgroup K (m + r) ↔
      x ∈ TauCeti.valuationBallAddSubgroup K r := by
  have hq : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hϖm : TauCeti.normalizedAbsoluteValue K ((ϖ ^ m : Kˣ) : K) =
      (Nat.card 𝓀[K] : ℚ≥0) ^ (-m) := by
    rw [TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
  have hpos : (0 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) ^ (-m) :=
    zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  rw [TauCeti.mem_valuationBallAddSubgroup_iff, TauCeti.mem_valuationBallAddSubgroup_iff,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul, hϖm, neg_add,
    zpow_add₀ hq, mul_le_mul_iff_right₀ hpos]

/-- For $m \le n$, the quotient of valuation balls $B_K(m) / B_K(n)$ is finite. -/
theorem finite_quotient_valuationBallAddSubgroup (m n : ℤ) (hmn : m ≤ n) :
    Finite (TauCeti.valuationBallAddSubgroup K m ⧸
      (TauCeti.valuationBallAddSubgroup K n).addSubgroupOf
        (TauCeti.valuationBallAddSubgroup K m)) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  let k : ℕ := (n - m).toNat
  have hk : m + (k : ℤ) = n := by
    rw [show (k : ℤ) = n - m from Int.toNat_of_nonneg (sub_nonneg.mpr hmn)]
    ring
  let φ : TauCeti.valuationBallAddSubgroup K 0 ≃+
      TauCeti.valuationBallAddSubgroup K m :=
    { toFun := fun x ↦ ⟨((ϖ ^ m : Kˣ) : K) * x, by
        simpa using (mul_zpow_mem_valuationBallAddSubgroup_iff hϖ m 0 x).mpr x.2⟩
      invFun := fun y ↦ ⟨((ϖ ^ (-m) : Kˣ) : K) * y, by
        have hy : ((ϖ ^ (-m) : Kˣ) : K) * y ∈
            TauCeti.valuationBallAddSubgroup K (-m + m) :=
          (mul_zpow_mem_valuationBallAddSubgroup_iff hϖ (-m) m y).mpr y.2
        simpa [neg_add_cancel] using hy⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change ((ϖ ^ (-m) : Kˣ) : K) * (((ϖ ^ m : Kˣ) : K) * x) = x
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_mul]
      right_inv := fun y ↦ Subtype.ext <| by
        change ((ϖ ^ m : Kˣ) : K) * (((ϖ ^ (-m) : Kˣ) : K) * y) = y
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
          one_mul]
      map_add' := fun x y ↦ Subtype.ext <| by
        change ((ϖ ^ m : Kˣ) : K) * ((x : K) + y) =
          ((ϖ ^ m : Kˣ) : K) * x + ((ϖ ^ m : Kˣ) : K) * y
        rw [mul_add] }
  have hmap : AddSubgroup.map φ.toAddMonoidHom
      ((TauCeti.valuationBallAddSubgroup K (k : ℤ)).addSubgroupOf
        (TauCeti.valuationBallAddSubgroup K 0)) =
      (TauCeti.valuationBallAddSubgroup K n).addSubgroupOf
        (TauCeti.valuationBallAddSubgroup K m) := by
    ext y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [φ, hk] using (mul_zpow_mem_valuationBallAddSubgroup_iff hϖ m (k : ℤ) x).mpr hx
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      have hy' : (y : K) ∈ TauCeti.valuationBallAddSubgroup K (m + (k : ℤ)) := hk ▸ hy
      have hmul : ((ϖ ^ m : Kˣ) : K) * (φ.symm y : K) = (y : K) := by
        change ((ϖ ^ m : Kˣ) : K) * (((ϖ ^ (-m) : Kˣ) : K) * (y : K)) = (y : K)
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
          one_mul]
      exact (mul_zpow_mem_valuationBallAddSubgroup_iff hϖ m (k : ℤ) (φ.symm y)).mp (hmul.symm ▸ hy')
  have e := QuotientAddGroup.congr
    ((TauCeti.valuationBallAddSubgroup K (k : ℤ)).addSubgroupOf
      (TauCeti.valuationBallAddSubgroup K 0))
    ((TauCeti.valuationBallAddSubgroup K n).addSubgroupOf
      (TauCeti.valuationBallAddSubgroup K m)) φ hmap
  have _ := finite_quotient_valuationBallAddSubgroup_zero_nat (K := K) k
  exact Finite.of_equiv _ e.toEquiv

/-- Every Schwartz--Bruhat function $f \in C_c^\infty(K)$ vanishes outside some valuation ball
$B_K(m)$ and is invariant under translation by some smaller valuation ball $B_K(n)$ with
$m \le n$. -/
theorem exists_valuationBall_support_and_invariance {f : K → ℂ}
    (hf : f ∈ TauCeti.localSchwartz K) :
    ∃ m n : ℤ, m ≤ n ∧
      (∀ x : K, x ∉ TauCeti.valuationBallAddSubgroup K m → f x = 0) ∧
      (∀ x : K, ∀ k ∈ TauCeti.valuationBallAddSubgroup K n, f (x + k) = f x) := by
  classical
  rw [TauCeti.mem_localSchwartz_iff] at hf
  rcases hf with ⟨hflc, hfcs⟩
  let U : ℕ → Set K := fun k ↦ (TauCeti.valuationBallAddSubgroup K (-(k : ℤ)) : Set K)
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦ isOpen_valuationBallAddSubgroup _
  have hcover : tsupport f ⊆ ⋃ k : ℕ, U k := by
    intro x _
    obtain ⟨r, hr⟩ := exists_mem_valuationBallAddSubgroup x
    refine Set.mem_iUnion.mpr ⟨(-r).toNat, ?_⟩
    exact valuationBallAddSubgroup_antitone (by omega) hr
  obtain ⟨s, hs⟩ := hfcs.isCompact.elim_finite_subcover U hU_open hcover
  let m : ℤ := -(s.sup id : ℕ)
  have hsupp : ∀ x : K, x ∉ TauCeti.valuationBallAddSubgroup K m → f x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun hxt ↦ hx ?_
    obtain ⟨k, hks, hxk⟩ := Set.mem_iUnion₂.mp (hs hxt)
    exact valuationBallAddSubgroup_antitone
      (neg_le_neg (Int.ofNat_le.mpr (Finset.le_sup (f := id) hks))) hxk
  have hloc : ∀ x : K, x ∈ TauCeti.valuationBallAddSubgroup K m →
      ∃ n : ℤ, m ≤ n ∧ ∀ k ∈ TauCeti.valuationBallAddSubgroup K n, f (x + k) = f x := by
    intro x _
    have hev : {y : K | f y = f x} ∈ 𝓝 (x + 0) := by
      rw [add_zero]
      exact hflc.eventually_eq x
    have hnhds : (fun k : K ↦ x + k) ⁻¹' {y : K | f y = f x} ∈ 𝓝 (0 : K) :=
      (continuous_const_add x).continuousAt.preimage_mem_nhds hev
    obtain ⟨n₀, -, hn₀⟩ := hasBasis_nhds_zero_valuationBallAddSubgroup.mem_iff.mp hnhds
    exact ⟨max m n₀, le_max_left _ _, fun k hk ↦
      hn₀ (valuationBallAddSubgroup_antitone (le_max_right m n₀) hk)⟩
  choose n hmn hn using hloc
  let V : K → Set K := fun x ↦
    if hx : x ∈ TauCeti.valuationBallAddSubgroup K m then
      x +ᵥ (TauCeti.valuationBallAddSubgroup K (n x hx) : Set K)
    else ∅
  have hV_open : ∀ x : K, IsOpen (V x) := fun x ↦ by
    by_cases hx : x ∈ TauCeti.valuationBallAddSubgroup K m
    · simp only [V, hx, ↓reduceDIte]
      exact (isOpen_valuationBallAddSubgroup _).vadd x
    · simp only [V, hx, ↓reduceDIte, isOpen_empty]
  have hV_cover : (TauCeti.valuationBallAddSubgroup K m : Set K) ⊆ ⋃ x : K, V x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    have hVx : V x = x +ᵥ (TauCeti.valuationBallAddSubgroup K (n x hx) : Set K) :=
      dite_eq_left (SetLike.mem_coe.mp hx)
    rw [hVx]
    exact ⟨0, zero_mem _, add_zero x⟩
  obtain ⟨t, ht⟩ :=
    (isCompact_valuationBallAddSubgroup m).elim_finite_subcover V hV_open hV_cover
  let exps : Finset ℤ := insert m (t.attach.image fun x ↦
    if hx : x.1 ∈ TauCeti.valuationBallAddSubgroup K m then n x.1 hx else m)
  let N : ℤ := exps.max' (Finset.insert_nonempty _ _)
  have hmN : m ≤ N := Finset.le_max' exps m (Finset.mem_insert_self _ _)
  refine ⟨m, N, hmN, hsupp, fun x k hk ↦ ?_⟩
  by_cases hxm : x ∈ TauCeti.valuationBallAddSubgroup K m
  · obtain ⟨x₀, hx₀t, hx₀V⟩ := Set.mem_iUnion₂.mp (ht hxm)
    have hx₀m : x₀ ∈ TauCeti.valuationBallAddSubgroup K m := by
      by_contra hnot
      simp only [V, hnot, ↓reduceDIte, Set.mem_empty_iff_false] at hx₀V
    simp only [V, hx₀m, ↓reduceDIte, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add] at hx₀V
    rcases hx₀V with ⟨u, hu, rfl⟩
    have hn_le : n x₀ hx₀m ≤ N := by
      refine Finset.le_max' exps _ (Finset.mem_insert_of_mem ?_)
      refine Finset.mem_image.mpr ⟨⟨x₀, hx₀t⟩, Finset.mem_attach _ _, ?_⟩
      simp [hx₀m]
    have hk' : k ∈ TauCeti.valuationBallAddSubgroup K (n x₀ hx₀m) :=
      valuationBallAddSubgroup_antitone hn_le hk
    have hfx : f (x₀ + u) = f x₀ := hn x₀ hx₀m u hu
    have hfxk : f (x₀ + (u + k)) = f x₀ :=
      hn x₀ hx₀m (u + k) (add_mem hu hk')
    rw [add_assoc, hfxk, hfx]
  · have hkm : k ∈ TauCeti.valuationBallAddSubgroup K m :=
      valuationBallAddSubgroup_antitone hmN hk
    have hxkm : x + k ∉ TauCeti.valuationBallAddSubgroup K m := fun hmem ↦
      hxm (by simpa using sub_mem hmem hkm)
    rw [hsupp _ hxkm, hsupp _ hxm]

/-- Multiplication by a unit $u \in U(K, 0) = \mathcal{O}_K^\times$ preserves every fractional
valuation ball `TauCeti.valuationBallAddSubgroup K n`. -/
theorem mul_mem_valuationBallAddSubgroup_of_unitFiltration_zero {u : Kˣ}
    (hu : u ∈ TauCeti.unitFiltration K 0) {n : ℤ} {x : K}
    (hx : x ∈ TauCeti.valuationBallAddSubgroup K n) :
    (u : K) * x ∈ TauCeti.valuationBallAddSubgroup K n := by
  have hu1 : TauCeti.normalizedAbsoluteValue K (u : K) = 1 :=
    (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mpr ((TauCeti.mem_unitFiltration_zero u).mp hu)
  rw [TauCeti.mem_valuationBallAddSubgroup_iff,
    TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx ⊢
  rwa [map_mul, hu1, one_mul]

/-- If $u \in U(K, k)$ lies in the $k$-th unit filtration subgroup, then $u - 1$ lies in the
fractional valuation ball $B_K(k)$. -/
theorem sub_one_mem_valuationBall_of_mem_unitFiltration {k : ℕ} {u : Kˣ}
    (hu : u ∈ TauCeti.unitFiltration K k) :
    (u : K) - 1 ∈ TauCeti.valuationBall K k := by
  obtain ⟨w, hw, hwu⟩ := (TauCeti.mem_unitFiltration_iff_exists).mp hu
  rw [← TauCeti.image_maximalIdeal_pow_eq_valuationBall k]
  refine ⟨(w : 𝒪[K]) - 1, hw, ?_⟩
  simpa using hwu

variable (K) in
/-- Left multiplicative translation representation of $\mathcal{O}_K^\times = U(K, 0)$ on
`TauCeti.localSchwartz K`, sending $u$ and $f$ to $x \mapsto f(u^{-1} x)$. -/
noncomputable def unitMulRep :
    TauCeti.unitFiltration K 0 →*
      (TauCeti.localSchwartz K →ₗ[ℂ] TauCeti.localSchwartz K) where
  toFun u :=
    { toFun := fun f ↦
        ⟨fun x ↦ (f : K → ℂ) (((u : Kˣ) : K)⁻¹ * x), by
          let e : K ≃ₜ K := Homeomorph.mulLeft₀ (((u : Kˣ) : K)⁻¹) (inv_ne_zero (u : Kˣ).ne_zero)
          exact TauCeti.localSchwartz_comp_homeomorph f.2 e⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp)
  map_mul' u v := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, Subgroup.coe_mul,
      Units.val_mul, mul_inv_rev, mul_assoc])

/-- Pointwise evaluation of `unitMulRep K`. -/
@[simp]
theorem unitMulRep_apply (u : TauCeti.unitFiltration K 0) (f : TauCeti.localSchwartz K)
    (x : K) :
    ((unitMulRep K u f : TauCeti.localSchwartz K) : K → ℂ) x =
      (f : K → ℂ) (((u : Kˣ) : K)⁻¹ * x) :=
  rfl

/-- Every $f \in C_c^\infty(K)$ is fixed by `unitMulRep K u` for all $u$ in some positive-depth
unit-filtration subgroup $U(K, k)$. -/
theorem exists_unitFiltration_stabilizes_localSchwartz (f : TauCeti.localSchwartz K) :
    ∃ k : ℕ, ∀ u : TauCeti.unitFiltration K 0,
      (u : Kˣ) ∈ TauCeti.unitFiltration K k → unitMulRep K u f = f := by
  obtain ⟨m, n, hmn, hsupp, hinv⟩ := exists_valuationBall_support_and_invariance f.2
  let k : ℕ := (n - m).toNat
  have hle : n ≤ (k : ℤ) + m := by
    have : (k : ℤ) = n - m := Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
    omega
  refine ⟨k, fun u hu ↦ Subtype.ext (funext fun x ↦ ?_)⟩
  rw [unitMulRep_apply]
  have huinv : (u : Kˣ)⁻¹ ∈ TauCeti.unitFiltration K k :=
    (TauCeti.unitFiltration K k).inv_mem hu
  by_cases hxm : x ∈ TauCeti.valuationBallAddSubgroup K m
  · have hdiff : (((u : Kˣ)⁻¹ : Kˣ) : K) - 1 ∈ TauCeti.valuationBall K k :=
      sub_one_mem_valuationBall_of_mem_unitFiltration huinv
    have hmul : ((((u : Kˣ)⁻¹ : Kˣ) : K) - 1) * x ∈
        TauCeti.valuationBallAddSubgroup K n := by
      rw [TauCeti.mem_valuationBallAddSubgroup_iff]
      exact (TauCeti.mul_mem_valuationBall hdiff hxm).imp id
        ((WithZero.exp_le_exp.mpr hle).trans)
    have heq : ((u : Kˣ) : K)⁻¹ * x = x + ((((u : Kˣ)⁻¹ : Kˣ) : K) - 1) * x := by
      rw [Units.val_inv_eq_inv_val]; ring
    rw [heq]
    exact hinv x _ hmul
  · have huxm : ((u : Kˣ) : K)⁻¹ * x ∉ TauCeti.valuationBallAddSubgroup K m := fun hmem ↦ by
      have hx_back := mul_mem_valuationBallAddSubgroup_of_unitFiltration_zero u.2 hmem
      rw [← mul_assoc, mul_inv_cancel₀ (u : Kˣ).ne_zero, one_mul] at hx_back
      exact hxm hx_back
    rw [hsupp _ huxm, hsupp _ hxm]

/-- The stabilizer `{u : TauCeti.unitFiltration K 0 | unitMulRep K u f = f}` of any
$f \in C_c^\infty(K)$ is an open subgroup of $\mathcal{O}_K^\times$. -/
theorem isOpen_stabilizer_unitMulRep (f : TauCeti.localSchwartz K) :
    IsOpen {u : TauCeti.unitFiltration K 0 | unitMulRep K u f = f} := by
  let H : Subgroup (TauCeti.unitFiltration K 0) :=
    { carrier := {u : TauCeti.unitFiltration K 0 | unitMulRep K u f = f}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv ↦ by
        change unitMulRep K (u * v) f = f
        rw [map_mul, mul_apply_eq_comp, hv, hu]
      inv_mem' := fun {u} hu ↦ by
        change unitMulRep K u⁻¹ f = f
        calc unitMulRep K u⁻¹ f
          _ = unitMulRep K u⁻¹ (unitMulRep K u f) := by rw [hu]
          _ = unitMulRep K (u⁻¹ * u) f := by rw [← mul_apply_eq_comp, ← map_mul]
          _ = f := by simp }
  obtain ⟨k, hk⟩ := exists_unitFiltration_stabilizes_localSchwartz f
  let Uk : Subgroup (TauCeti.unitFiltration K 0) :=
    (TauCeti.unitFiltration K k).subgroupOf (TauCeti.unitFiltration K 0)
  have hUk_open : IsOpen (Uk : Set (TauCeti.unitFiltration K 0)) :=
    (TauCeti.isOpen_unitFiltration k).preimage continuous_subtype_val
  have hUk_le : Uk ≤ H := fun u hu ↦ hk u hu
  exact H.isOpen_of_mem_nhds (mem_of_superset (hUk_open.mem_nhds (one_mem Uk)) hUk_le)

end LocalFieldCompactOpen

/-! ### 2. Rapid-Decay Spaces on `ℤ` and `Kˣ` and Strict Inclusion -/

section UnitsSchwartz

/-- Rapid decay on $\mathbb{Z}$: $(1 + |n|)^d \|a(n)\|$ is bounded for every $d \in \mathbb{N}$. -/
def IsRapidDecayZ (a : ℤ → ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ n : ℤ, (1 + |(n : ℝ)|) ^ d * ‖a n‖ ≤ C

/-- Definitional equality for `IsRapidDecayZ`. -/
theorem isRapidDecayZ_def (a : ℤ → ℂ) :
    IsRapidDecayZ a = (∀ d : ℕ, ∃ C : ℝ, ∀ n : ℤ, (1 + |(n : ℝ)|) ^ d * ‖a n‖ ≤ C) :=
  rfl

/-- Characterization of `IsRapidDecayZ`. -/
@[simp, grind =]
theorem isRapidDecayZ_iff {a : ℤ → ℂ} :
    IsRapidDecayZ a ↔ ∀ d : ℕ, ∃ C : ℝ, ∀ n : ℤ, (1 + |(n : ℝ)|) ^ d * ‖a n‖ ≤ C :=
  Iff.rfl

/-- The $\mathbb{C}$-submodule $\mathcal{S}(\mathbb{Z}) \subseteq (\mathbb{Z} \to \mathbb{C})$
of rapidly decreasing sequences on $\mathbb{Z}$. -/
def rapidDecayZSubmodule : Submodule ℂ (ℤ → ℂ) where
  carrier := {a : ℤ → ℂ | IsRapidDecayZ a}
  zero_mem' := fun _ ↦ ⟨0, fun _ ↦ by simp⟩
  add_mem' := fun {a b} ha hb d ↦ by
    obtain ⟨C₁, hC₁⟩ := ha d
    obtain ⟨C₂, hC₂⟩ := hb d
    refine ⟨C₁ + C₂, fun n ↦ ?_⟩
    have htri : ‖(a + b) n‖ ≤ ‖a n‖ + ‖b n‖ := norm_add_le (a n) (b n)
    have hnn : 0 ≤ (1 + |(n : ℝ)|) ^ d := by positivity
    calc (1 + |(n : ℝ)|) ^ d * ‖(a + b) n‖
      _ ≤ (1 + |(n : ℝ)|) ^ d * (‖a n‖ + ‖b n‖) := mul_le_mul_of_nonneg_left htri hnn
      _ = (1 + |(n : ℝ)|) ^ d * ‖a n‖ + (1 + |(n : ℝ)|) ^ d * ‖b n‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ n) (hC₂ n)
  smul_mem' := fun c {a} ha d ↦ by
    obtain ⟨C, hC⟩ := ha d
    refine ⟨‖c‖ * C, fun n ↦ ?_⟩
    calc (1 + |(n : ℝ)|) ^ d * ‖(c • a) n‖
      _ = ‖c‖ * ((1 + |(n : ℝ)|) ^ d * ‖a n‖) := by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg c)

/-- Definitional carrier of `rapidDecayZSubmodule`. -/
theorem rapidDecayZSubmodule_def :
    (rapidDecayZSubmodule : Set (ℤ → ℂ)) = {a : ℤ → ℂ | IsRapidDecayZ a} :=
  rfl

/-- Membership characterization for `rapidDecayZSubmodule`. -/
@[simp, grind =]
theorem mem_rapidDecayZSubmodule_iff {a : ℤ → ℂ} :
    a ∈ rapidDecayZSubmodule ↔ IsRapidDecayZ a :=
  Iff.rfl

section LocalFieldUnitsSchwartz

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The canonical Schwartz space $\mathcal{S}(K^\times) \subseteq (K^\times \to \mathbb{C})$ of
smooth (right-$U(K, k)$-invariant for some $k \in \mathbb{N}$) functions of rapid decay in
$|v_K(x)|$. Defined canonically with no choice of uniformizer. -/
def unitsSchwartzSubmodule : Submodule ℂ (Kˣ → ℂ) where
  carrier := {f : Kˣ → ℂ |
    (∃ k : ℕ, ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K k, f (x * u) = f x) ∧
    (∀ d : ℕ, ∃ C : ℝ, ∀ x : Kˣ,
      (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖f x‖ ≤ C)}
  zero_mem' := ⟨⟨0, fun _ _ _ ↦ rfl⟩, fun _ ↦ ⟨0, fun _ ↦ by simp⟩⟩
  add_mem' := fun {f g} ⟨⟨kf, hkf⟩, hdf⟩ ⟨⟨kg, hkg⟩, hdg⟩ ↦ by
    refine ⟨⟨max kf kg, fun x u hu ↦ ?_⟩, fun d ↦ ?_⟩
    · have hf_u := hkf x u (TauCeti.unitFiltration_antitone (le_max_left kf kg) hu)
      have hg_u := hkg x u (TauCeti.unitFiltration_antitone (le_max_right kf kg) hu)
      simp only [Pi.add_apply, hf_u, hg_u]
    · obtain ⟨Cf, hCf⟩ := hdf d
      obtain ⟨Cg, hCg⟩ := hdg d
      refine ⟨Cf + Cg, fun x ↦ ?_⟩
      have hnn : 0 ≤ (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d := by positivity
      calc (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖(f + g) x‖
        _ ≤ (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * (‖f x‖ + ‖g x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) hnn
        _ = (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖f x‖ +
              (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖g x‖ := mul_add _ _ _
        _ ≤ Cf + Cg := add_le_add (hCf x) (hCg x)
  smul_mem' := fun c {f} ⟨⟨k, hk⟩, hdf⟩ ↦ by
    refine ⟨⟨k, fun x u hu ↦ ?_⟩, fun d ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hk x u hu]
    · obtain ⟨C, hC⟩ := hdf d
      refine ⟨‖c‖ * C, fun x ↦ ?_⟩
      calc (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖(c • f) x‖
        _ = ‖c‖ * ((1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖f x‖) := by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
        _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- Definitional carrier of `unitsSchwartzSubmodule K`. -/
theorem unitsSchwartzSubmodule_def :
    (unitsSchwartzSubmodule K : Set (Kˣ → ℂ)) = {f : Kˣ → ℂ |
      (∃ k : ℕ, ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K k, f (x * u) = f x) ∧
      (∀ d : ℕ, ∃ C : ℝ, ∀ x : Kˣ,
        (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖f x‖ ≤ C)} :=
  rfl

/-- Membership characterization for `unitsSchwartzSubmodule K`. -/
@[simp, grind =]
theorem mem_unitsSchwartzSubmodule_iff {f : Kˣ → ℂ} :
    f ∈ unitsSchwartzSubmodule K ↔
      (∃ k : ℕ, ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K k, f (x * u) = f x) ∧
      (∀ d : ℕ, ∃ C : ℝ, ∀ x : Kˣ,
        (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖f x‖ ≤ C) :=
  Iff.rfl

/-- Every compactly supported locally constant function on $K^\times$ belongs to
$\mathcal{S}(K^\times)$: $C_c^\infty(K^\times) \le \mathcal{S}(K^\times)$. -/
theorem localSchwartz_units_le_unitsSchwartz :
    TauCeti.localSchwartz Kˣ ≤ unitsSchwartzSubmodule K := by
  classical
  intro f hf
  rw [TauCeti.mem_localSchwartz_iff] at hf
  rcases hf with ⟨hflc, hfcs⟩
  rw [mem_unitsSchwartzSubmodule_iff]
  refine ⟨?_, ?_⟩
  · let T : Set (Multiplicative ℤ) := TauCeti.normalizedValuation K '' tsupport f
    have hT_fin : T.Finite :=
      (hfcs.isCompact.image (TauCeti.continuous_normalizedValuation K)).finite_of_discrete
    let S : Set Kˣ := TauCeti.normalizedValuation K ⁻¹' T
    obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
    let e := TauCeti.unitsEquivIntProd K ϖ hϖ
    have hS_pre : S = e ⁻¹' (T ×ˢ Set.univ) := by
      ext x
      simp [S, e]
    have _ : CompactSpace (TauCeti.unitFiltration K 0) :=
      isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration 0)
    have hS_compact : IsCompact S := by
      rw [hS_pre]
      exact e.toHomeomorph.isCompact_preimage.mpr (hT_fin.isCompact.prod isCompact_univ)
    have hloc : ∀ x : Kˣ, x ∈ S →
        ∃ k : ℕ, ∀ u ∈ TauCeti.unitFiltration K k, f (x * u) = f x := by
      intro x _
      have hev : {y : Kˣ | f y = f x} ∈ 𝓝 (x * 1) := by
        rw [mul_one]
        exact hflc.eventually_eq x
      have hnhds : (fun u : Kˣ ↦ x * u) ⁻¹' {y : Kˣ | f y = f x} ∈ 𝓝 (1 : Kˣ) :=
        (continuous_const_mul x).continuousAt.preimage_mem_nhds hev
      obtain ⟨k, -, hk⟩ := TauCeti.hasBasis_nhds_one_unitFiltration.mem_iff.mp hnhds
      exact ⟨k, fun u hu ↦ hk hu⟩
    choose k hk using hloc
    let V : Kˣ → Set Kˣ := fun x ↦
      if hx : x ∈ S then (fun u : Kˣ ↦ x * u) '' (TauCeti.unitFiltration K (k x hx) : Set Kˣ)
      else ∅
    have hV_open : ∀ x : Kˣ, IsOpen (V x) := fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [V, hx, ↓reduceDIte]
        exact (Homeomorph.mulLeft x).isOpenMap _ (TauCeti.isOpen_unitFiltration _)
      · simp only [V, hx, ↓reduceDIte, isOpen_empty]
    have hV_cover : S ⊆ ⋃ x : Kˣ, V x := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      have hVx : V x = (fun u : Kˣ ↦ x * u) '' (TauCeti.unitFiltration K (k x hx) : Set Kˣ) := by
        simp only [V, hx, ↓reduceDIte]
      rw [hVx]
      exact ⟨1, one_mem _, mul_one x⟩
    obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover V hV_open hV_cover
    let K_depth : ℕ := t.attach.sup fun x ↦ if hx : x.1 ∈ S then k x.1 hx else 0
    refine ⟨K_depth, fun x u hu ↦ ?_⟩
    have hu0 : TauCeti.normalizedValuation K u = 1 :=
      (TauCeti.ker_normalizedValuation K).ge (TauCeti.unitFiltration_antitone (Nat.zero_le _) hu)
    by_cases hxS : x ∈ S
    · obtain ⟨x₀, hx₀t, hx₀V⟩ := Set.mem_iUnion₂.mp (ht hxS)
      have hx₀S : x₀ ∈ S := by
        by_contra hnot
        simp only [V, hnot, ↓reduceDIte, Set.mem_empty_iff_false] at hx₀V
      simp only [V, hx₀S, ↓reduceDIte, Set.mem_image, SetLike.mem_coe] at hx₀V
      rcases hx₀V with ⟨v, hv, rfl⟩
      have hk_le : k x₀ hx₀S ≤ K_depth := by
        have hle := Finset.le_sup (f := fun y : {y // y ∈ t} ↦
          if hy : y.1 ∈ S then k y.1 hy else 0) (Finset.mem_attach t ⟨x₀, hx₀t⟩)
        simpa [hx₀S] using hle
      have hu' : u ∈ TauCeti.unitFiltration K (k x₀ hx₀S) :=
        TauCeti.unitFiltration_antitone hk_le hu
      rw [mul_assoc, hk x₀ hx₀S (v * u) (mul_mem hv hu'), hk x₀ hx₀S v hv]
    · have hxuS : x * u ∉ S := fun hmem ↦ hxS <| by
        change TauCeti.normalizedValuation K x ∈ T
        have hmem' : TauCeti.normalizedValuation K (x * u) ∈ T := hmem
        rwa [map_mul, hu0, mul_one] at hmem'
      have hx_ts : x ∉ tsupport f := fun hx_t ↦ hxS ⟨x, hx_t, rfl⟩
      have hxu_ts : x * u ∉ tsupport f := fun hxu_t ↦ hxuS ⟨x * u, hxu_t, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport hxu_ts, image_eq_zero_of_notMem_tsupport hx_ts]
  · intro d
    let g : Kˣ → ℝ := fun x ↦
      (1 + |((TauCeti.normalizedValuation K x).toAdd : ℝ)|) ^ d * ‖f x‖
    have hg_cont : Continuous g := by
      have h1 : Continuous (fun m : Multiplicative ℤ ↦ (1 + |(m.toAdd : ℝ)|) ^ d) :=
        continuous_of_discreteTopology
      exact (h1.comp (TauCeti.continuous_normalizedValuation K)).mul hflc.continuous.norm
    obtain ⟨C, hC⟩ := (hfcs.isCompact.image hg_cont).bddAbove
    refine ⟨max 0 C, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact le_trans (hC ⟨x, hx, rfl⟩) (le_max_right 0 C)
    · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]

variable (K) in
/-- The $\mathcal{O}_K^\times$-invariant subspace $\mathcal{S}(K^\times)^{\mathcal{O}_K^\times}$
of functions in `unitsSchwartzSubmodule K` invariant under $U(K, 0) = \mathcal{O}_K^\times$. -/
def unitInvariantUnitsSchwartz : Submodule ℂ (Kˣ → ℂ) where
  carrier := {f : Kˣ → ℂ | f ∈ unitsSchwartzSubmodule K ∧
    ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K 0, f (x * u) = f x}
  zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ rfl⟩
  add_mem' := fun {f g} ⟨hf, hfinv⟩ ⟨hg, hginv⟩ ↦
    ⟨add_mem hf hg, fun x u hu ↦ by simp only [Pi.add_apply, hfinv x u hu, hginv x u hu]⟩
  smul_mem' := fun c {f} ⟨hf, hfinv⟩ ↦
    ⟨(unitsSchwartzSubmodule K).smul_mem c hf,
      fun x u hu ↦ by simp only [Pi.smul_apply, smul_eq_mul, hfinv x u hu]⟩

/-- Definitional carrier of `unitInvariantUnitsSchwartz K`. -/
theorem unitInvariantUnitsSchwartz_def :
    (unitInvariantUnitsSchwartz K : Set (Kˣ → ℂ)) =
      {f : Kˣ → ℂ | f ∈ unitsSchwartzSubmodule K ∧
        ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K 0, f (x * u) = f x} :=
  rfl

/-- Membership characterization for `unitInvariantUnitsSchwartz K`. -/
@[simp, grind =]
theorem mem_unitInvariantUnitsSchwartz_iff {f : Kˣ → ℂ} :
    f ∈ unitInvariantUnitsSchwartz K ↔ f ∈ unitsSchwartzSubmodule K ∧
      ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K 0, f (x * u) = f x :=
  Iff.rfl

private lemma apply_eq_of_normalizedValuation_eq {f : Kˣ → ℂ}
    (hf : ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K 0, f (x * u) = f x)
    {x y : Kˣ} (hxy : TauCeti.normalizedValuation K x = TauCeti.normalizedValuation K y) :
    f y = f x := by
  have hker : x⁻¹ * y ∈ TauCeti.unitFiltration K 0 := by
    rw [← TauCeti.ker_normalizedValuation, MonoidHom.mem_ker, map_mul, map_inv, hxy,
      inv_mul_cancel]
  simpa using hf x (x⁻¹ * y) hker

variable (K) in
/-- The canonical $\mathbb{C}$-linear equivalence
$\mathcal{S}(\mathbb{Z}) \simeq_{\mathbb{C}} \mathcal{S}(K^\times)^{\mathcal{O}_K^\times}$
sending a rapid-decay sequence $a : \mathbb{Z} \to \mathbb{C}$ to $x \mapsto a(v_K(x))$. -/
noncomputable def rapidDecayZEquivUnitInvariantUnitsSchwartz :
    rapidDecayZSubmodule ≃ₗ[ℂ] unitInvariantUnitsSchwartz K where
  toFun a :=
    ⟨fun x : Kˣ ↦ (a : ℤ → ℂ) (TauCeti.normalizedValuation K x).toAdd, by
      rw [mem_unitInvariantUnitsSchwartz_iff, mem_unitsSchwartzSubmodule_iff]
      have hinv : ∀ x : Kˣ, ∀ u ∈ TauCeti.unitFiltration K 0,
          (a : ℤ → ℂ) (TauCeti.normalizedValuation K (x * u)).toAdd =
            (a : ℤ → ℂ) (TauCeti.normalizedValuation K x).toAdd := by
        intro x u hu
        have hu1 : TauCeti.normalizedValuation K u = 1 :=
          (TauCeti.ker_normalizedValuation K).ge hu
        rw [map_mul, hu1, mul_one]
      refine ⟨⟨⟨0, hinv⟩, fun d ↦ ?_⟩, hinv⟩
      obtain ⟨C, hC⟩ := a.2 d
      exact ⟨C, fun x ↦ hC (TauCeti.normalizedValuation K x).toAdd⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  invFun f :=
    ⟨fun n : ℤ ↦ (f : Kˣ → ℂ)
        (TauCeti.normalizedValuation_surjective (K := K) (Multiplicative.ofAdd n)).choose,
      by
        intro d
        obtain ⟨C, hC⟩ := ((mem_unitsSchwartzSubmodule_iff).mp f.2.1).2 d
        refine ⟨C, fun n ↦ ?_⟩
        let x := (TauCeti.normalizedValuation_surjective (K := K) (Multiplicative.ofAdd n)).choose
        have hx : (TauCeti.normalizedValuation K x).toAdd = n := by
          have h :=
            (TauCeti.normalizedValuation_surjective (K := K) (Multiplicative.ofAdd n)).choose_spec
          rw [h, toAdd_ofAdd]
        simpa [hx] using hC x⟩
  left_inv a := Subtype.ext (funext fun n ↦ by
    have h :=
      (TauCeti.normalizedValuation_surjective (K := K) (Multiplicative.ofAdd n)).choose_spec
    simp only [h, toAdd_ofAdd])
  right_inv f := Subtype.ext (funext fun x ↦ by
    let n := (TauCeti.normalizedValuation K x).toAdd
    let y := (TauCeti.normalizedValuation_surjective (K := K) (Multiplicative.ofAdd n)).choose
    have hy : TauCeti.normalizedValuation K y = TauCeti.normalizedValuation K x := by
      have h :=
        (TauCeti.normalizedValuation_surjective (K := K) (Multiplicative.ofAdd n)).choose_spec
      rw [h, ofAdd_toAdd]
    exact apply_eq_of_normalizedValuation_eq f.2.2 hy.symm)

/-- Pointwise evaluation of `rapidDecayZEquivUnitInvariantUnitsSchwartz K`. -/
@[simp]
theorem rapidDecayZEquivUnitInvariantUnitsSchwartz_apply
    (a : rapidDecayZSubmodule) (x : Kˣ) :
    ((rapidDecayZEquivUnitInvariantUnitsSchwartz K a : unitInvariantUnitsSchwartz K) : Kˣ → ℂ) x =
      (a : ℤ → ℂ) (TauCeti.normalizedValuation K x).toAdd :=
  rfl

/-- Evaluating the inverse of `rapidDecayZEquivUnitInvariantUnitsSchwartz K` at $v_K(x)$
recovers $f(x)$. -/
@[simp]
theorem rapidDecayZEquivUnitInvariantUnitsSchwartz_symm_apply_toAdd
    (f : unitInvariantUnitsSchwartz K) (x : Kˣ) :
    (((rapidDecayZEquivUnitInvariantUnitsSchwartz K).symm f : rapidDecayZSubmodule) : ℤ → ℂ)
        (TauCeti.normalizedValuation K x).toAdd =
      (f : Kˣ → ℂ) x :=
  congrArg (fun g : unitInvariantUnitsSchwartz K ↦ (g : Kˣ → ℂ) x)
    ((rapidDecayZEquivUnitInvariantUnitsSchwartz K).apply_symm_apply f)

/-- Evaluating the inverse of `rapidDecayZEquivUnitInvariantUnitsSchwartz K` at any integer
$n = v_K(x)$ equals $f(x)$. -/
theorem rapidDecayZEquivUnitInvariantUnitsSchwartz_symm_apply_eq
    (f : unitInvariantUnitsSchwartz K) {n : ℤ} {x : Kˣ}
    (hx : (TauCeti.normalizedValuation K x).toAdd = n) :
    (((rapidDecayZEquivUnitInvariantUnitsSchwartz K).symm f : rapidDecayZSubmodule) : ℤ → ℂ) n =
      (f : Kˣ → ℂ) x := by
  subst hx
  exact rapidDecayZEquivUnitInvariantUnitsSchwartz_symm_apply_toAdd f x

private lemma real_one_add_abs_pow_mul_exp_neg_sq_le (d : ℕ) (n : ℤ) :
    (1 + |(n : ℝ)|) ^ d * Real.exp (-((n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) := by
  have hexp_pos : 0 < Real.exp ((n : ℝ) ^ 2) := Real.exp_pos _
  have htay : ((n : ℝ) ^ 2) ^ d / (d.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) :=
    Real.pow_div_factorial_le_exp ((n : ℝ) ^ 2) (sq_nonneg _) d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  have hbound : ((n : ℝ) ^ 2) ^ d * Real.exp (-((n : ℝ) ^ 2)) ≤ (d.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_iff₀ hexp_pos]
    rw [div_le_iff₀ hfac_pos] at htay
    linarith [htay]
  by_cases hn : n = 0
  · subst hn
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    simpa using mul_le_mul h1 h2 (by norm_num) (by positivity)
  · have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast h1
    have hsq : 1 + |(n : ℝ)| ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)| := by linarith
      have h2 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
        calc |(n : ℝ)| = 1 * |(n : ℝ)| := (one_mul _).symm
          _ ≤ |(n : ℝ)| * |(n : ℝ)| := mul_le_mul_of_nonneg_right hn_abs (abs_nonneg _)
          _ = (n : ℝ) ^ 2 := by rw [← sq, sq_abs]
      linarith
    have hpow : (1 + |(n : ℝ)|) ^ d ≤ (2 : ℝ) ^ d * ((n : ℝ) ^ 2) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hsq d
    calc (1 + |(n : ℝ)|) ^ d * Real.exp (-((n : ℝ) ^ 2))
      _ ≤ ((2 : ℝ) ^ d * ((n : ℝ) ^ 2) ^ d) * Real.exp (-((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = (2 : ℝ) ^ d * (((n : ℝ) ^ 2) ^ d * Real.exp (-((n : ℝ) ^ 2))) := by ring
      _ ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)

variable (K) in
private noncomputable def gaussianUnits (x : Kˣ) : ℂ :=
  (Real.exp (-(((TauCeti.normalizedValuation K x).toAdd : ℝ) ^ 2)) : ℂ)

private lemma gaussianUnits_mem_unitsSchwartzSubmodule :
    gaussianUnits K ∈ unitsSchwartzSubmodule K := by
  rw [mem_unitsSchwartzSubmodule_iff]
  refine ⟨⟨0, fun x u hu ↦ ?_⟩, fun d ↦ ⟨(2 : ℝ) ^ d * (d.factorial : ℝ), fun x ↦ ?_⟩⟩
  · have hu1 : TauCeti.normalizedValuation K u = 1 :=
      (TauCeti.ker_normalizedValuation K).ge hu
    simp [gaussianUnits, hu1]
  · simp only [gaussianUnits, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact real_one_add_abs_pow_mul_exp_neg_sq_le d (TauCeti.normalizedValuation K x).toAdd

private lemma gaussianUnits_notMem_localSchwartz :
    gaussianUnits K ∉ TauCeti.localSchwartz Kˣ := by
  intro hg
  rw [TauCeti.mem_localSchwartz_iff] at hg
  have hsupp : Function.support (gaussianUnits K) = Set.univ := by
    ext x
    simp [gaussianUnits]
  have huniv : tsupport (gaussianUnits K) = Set.univ := by
    rw [tsupport, hsupp, closure_univ]
  have hcomp : IsCompact (Set.univ : Set Kˣ) := huniv ▸ hg.2.isCompact
  have hrange : Set.range (TauCeti.normalizedValuation K) = Set.univ :=
    (TauCeti.normalizedValuation_surjective (K := K)).range_eq
  have himg : IsCompact (Set.univ : Set (Multiplicative ℤ)) := by
    rw [← hrange, ← Set.image_univ]
    exact hcomp.image (TauCeti.continuous_normalizedValuation K)
  have _ : Finite (Multiplicative ℤ) := Finite.of_finite_univ himg.finite_of_discrete
  have _ : Finite ℤ := Finite.of_equiv (Multiplicative ℤ) Multiplicative.toAdd
  exact not_finite ℤ

/-- The containment $C_c^\infty(K^\times) < \mathcal{S}(K^\times)$ is strict, witnessed by the
nowhere-vanishing Gaussian $x \mapsto \exp(-v_K(x)^2)$. -/
theorem localSchwartz_units_lt_unitsSchwartz :
    TauCeti.localSchwartz Kˣ < unitsSchwartzSubmodule K :=
  lt_of_le_not_ge localSchwartz_units_le_unitsSchwartz
    fun hle ↦ gaussianUnits_notMem_localSchwartz (hle gaussianUnits_mem_unitsSchwartzSubmodule)

end LocalFieldUnitsSchwartz

end UnitsSchwartz

/-! ### 3. Concrete Strict-Inclusion Witness on `ℚ_2` -/

section PadicTwoWitness

/-- Concrete witness on $\mathbb{Q}_2$: $C_c^\infty(\mathbb{Q}_2^\times) <
\mathcal{S}(\mathbb{Q}_2^\times)$, realized by the rapid-decay unit-invariant Gaussian
$x \mapsto \exp(-v_2(x)^2)$ which takes value $1$ at $x = 1$ and $e^{-1}$ at $x = 2$. -/
theorem localSchwartz_units_lt_unitsSchwartz_padic_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    TauCeti.localSchwartz ℚ_[2]ˣ < unitsSchwartzSubmodule ℚ_[2] ∧
      ∃ f : ℚ_[2]ˣ → ℂ,
        f ∈ unitsSchwartzSubmodule ℚ_[2] ∧
        f ∉ TauCeti.localSchwartz ℚ_[2]ˣ ∧
        f 1 = 1 ∧
        f (Units.mk0 (2 : ℚ_[2]) two_ne_zero) = (Real.exp (-1) : ℂ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨localSchwartz_units_lt_unitsSchwartz, gaussianUnits ℚ_[2],
    gaussianUnits_mem_unitsSchwartzSubmodule, gaussianUnits_notMem_localSchwartz, ?_, ?_⟩
  · simp [gaussianUnits]
  · have h2 := Padic.toAdd_normalizedValuation_mk0_natCast_pow 2 1 (by norm_num)
    simp only [gaussianUnits, Nat.cast_ofNat, pow_one] at h2 ⊢
    rw [h2]
    norm_num

end PadicTwoWitness

end AdelicTheta
