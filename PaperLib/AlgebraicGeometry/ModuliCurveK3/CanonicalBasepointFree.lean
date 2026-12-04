module

public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

/-!
# Basepoint-Freeness of Canonical Linear Series

This file proves basepoint-freeness of canonical linear series on positive-genus algebraic
function fields with exact constants, together with two standard corollaries:

1. Over an infinite constant field, every positive-genus function field admits an effective
   canonical divisor avoiding any prescribed finite set of places.
2. Any divisor `K` with `deg K ≤ 2g - 2` and `dim K ≥ g` is a canonical divisor.

It also records helper results on local Artinian quotients `𝒪_P / 𝔪_P^n` used for canonical
divisor pushforward.

## Main results

* `AlgebraicGeometry.dim_eq_zero_of_degree_lt_zero`: negative-degree divisors have dimension `0`.
* `AlgebraicGeometry.placeQuot_finrank_general`: `dim_k (𝒪_P / 𝔪_P^n) = n * deg P`.
* `AlgebraicGeometry.dim_sub_place_lt_of_genus_pos`: basepoint-freeness of canonical series.
* `AlgebraicGeometry.exists_effective_canonical_disjoint`: effective canonical divisor disjoint
  from a finite set of places over an infinite field.
* `AlgebraicGeometry.isRiemannRochDivisor_of_le_deg_of_ge_dim`: numerical characterization of
  canonical divisors.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section CanonicalBasepointFree

/-- Over an infinite field `k`, a vector space is not covered by finitely many proper subspaces. -/
private theorem exists_notMem_finset_submodules_of_infinite {k V : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] {ι : Type*} (s : Finset ι) (W : ι → Submodule k V)
    (hproper : ∀ i ∈ s, W i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih fun i hi ↦ hproper i (Finset.mem_insert_of_mem hi)
    have hex_w : ∃ w : V, w ∉ W a := by
      by_contra hall
      push Not at hall
      exact hproper a (Finset.mem_insert_self a s) (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨w, hw⟩ := hex_w
    by_cases hva : v ∉ W a
    · exact ⟨v, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hva
        · exact hv i his⟩
    · push Not at hva
      have hbad_sub : ∀ i ∈ s, (Set.Finite {c : k | v + c • w ∈ W i}) := by
        intro i hi
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ ?_
        by_contra hne
        have hdiff : (c₁ - c₂) • w ∈ W i := by
          have h1 : (v + c₁ • w) - (v + c₂ • w) ∈ W i := Submodule.sub_mem (W i) hc₁ hc₂
          simpa only [add_sub_add_left_eq_sub, sub_smul] using h1
        have hw_mem : w ∈ W i := by
          have := Submodule.smul_mem (W i) (c₁ - c₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hv_mem : v ∈ W i := by
          have h1 : (v + c₁ • w) - c₁ • w ∈ W i :=
            Submodule.sub_mem (W i) hc₁ (Submodule.smul_mem (W i) c₁ hw_mem)
          simpa using h1
        exact hv i hi hv_mem
      have hfin : (({0} : Set k) ∪ ⋃ i ∈ (s : Set ι), {c : k | v + c • w ∈ W i}).Finite :=
        (Set.finite_singleton 0).union (s.finite_toSet.biUnion fun i hi ↦ hbad_sub i hi)
      obtain ⟨c, hc⟩ := hfin.exists_notMem
      have hc0 : c ≠ 0 := fun h0 ↦ hc (Or.inl h0)
      have hcs : ∀ i ∈ s, v + c • w ∉ W i := fun i hi hmem ↦
        hc (Or.inr (Set.mem_biUnion hi hmem))
      refine ⟨v + c • w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have hcw : c • w ∈ W i := by
          have := Submodule.sub_mem (W i) hmem hva
          simpa using this
        have hw' : w ∈ W i := by
          have := Submodule.smul_mem (W i) c⁻¹ hcw
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        exact hw hw'
      · exact hcs i his

/-- Any divisor of strictly negative degree has zero Riemann--Roch dimension. -/
theorem dim_eq_zero_of_degree_lt_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {D : Divisor k F} (hD : D.degree < 0) : Divisor.dim D = 0 := by
  rw [Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hf0
  have hnonneg : 0 ≤ D + Divisor.principal hF (Units.mk0 f hf0) := by
    intro P
    change 0 ≤ (D + Divisor.principal hF (Units.mk0 f hf0)).coeff P
    have hcoeff : (D + Divisor.principal hF (Units.mk0 f hf0)).coeff P = D.coeff P + P.ord f := by
      simp [Divisor.coeff_principal]
    have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
    omega
  have hdeg_nn : 0 ≤ (D + Divisor.principal hF (Units.mk0 f hf0)).degree := by
    rw [Divisor.degree_eq_sum_support]
    refine Finset.sum_nonneg fun P _ ↦ ?_
    exact mul_nonneg (hnonneg P) (Nat.cast_nonneg _)
  rw [map_add, Divisor.degree_principal hF, add_zero] at hdeg_nn
  omega

/-- Membership in `IsLocalRing.maximalIdeal P.integers ^ n` is characterized by order `≥ n`. -/
theorem mem_maximalIdeal_pow_iff {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (n : ℕ) (x : P.integers) :
    x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔ x.1 = 0 ∨ (n : ℤ) ≤ P.ord x.1 := by
  rw [P.mem_maximalIdeal_pow_iff_coe_mem_filtration]
  by_cases hx0 : x.1 = 0
  · simp [hx0]
  · simp [hx0, P.mem_filtration_iff_le_ord hx0]

/-- Membership in `IsLocalRing.maximalIdeal P.integers` is characterized by positive order. -/
theorem mem_maximalIdeal_iff_ord_pos {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (x : P.integers) :
    x ∈ IsLocalRing.maximalIdeal P.integers ↔ x.1 = 0 ∨ 1 ≤ P.ord x.1 := by
  have h := mem_maximalIdeal_pow_iff P 1 x
  simpa using h

/-- The `k`-dimension of `P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n)` equals
`n * P.degree`. -/
theorem placeQuot_finrank_general {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) (n : ℕ) :
    let _ : Algebra k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n)) :=
      Ideal.Quotient.algebra k
    FiniteDimensional k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n)) ∧
      Module.finrank k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n)) =
        n * P.degree := by
  classical
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  obtain ⟨π, hπu⟩ := P.exists_isUniformizer
  have hπ : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπu
  have hπ_ne : π ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hπ; omega
  have hπ_int : π ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  let πO : P.integers := ⟨π, hπ_int⟩
  induction n with
  | zero =>
    let _ : Algebra k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ 0)) :=
      Ideal.Quotient.algebra k
    have hsub : Subsingleton (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ 0)) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]
      trivial
    have hfd0 : FiniteDimensional k (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ 0)) :=
      ⟨⟨∅, by
        ext x
        simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, Submodule.mem_top,
          iff_true]
        exact hsub.elim x 0⟩⟩
    exact ⟨hfd0, by rw [Module.finrank_zero_of_subsingleton, zero_mul]⟩
  | succ m ih =>
    let 𝔪 := IsLocalRing.maximalIdeal P.integers
    let _ : Algebra k (P.integers ⧸ (𝔪 ^ m)) := Ideal.Quotient.algebra k
    let _ : Algebra k (P.integers ⧸ (𝔪 ^ (m + 1))) := Ideal.Quotient.algebra k
    have _ : FiniteDimensional k (P.integers ⧸ (𝔪 ^ m)) := ih.1
    have hle : 𝔪 ^ (m + 1) ≤ 𝔪 ^ m := Ideal.pow_le_pow_right (Nat.le_succ m)
    let projRing : (P.integers ⧸ (𝔪 ^ (m + 1))) →+* (P.integers ⧸ (𝔪 ^ m)) :=
      Ideal.Quotient.factor hle
    let proj : (P.integers ⧸ (𝔪 ^ (m + 1))) →ₗ[k] (P.integers ⧸ (𝔪 ^ m)) :=
      { toFun := projRing
        map_add' := projRing.map_add
        map_smul' := fun c x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk (𝔪 ^ m) (algebraMap k P.integers c * a) =
            c • Ideal.Quotient.mk (𝔪 ^ m) a
          rw [map_mul]; rfl }
    have hsurj : Function.Surjective proj := Ideal.Quotient.factor_surjective hle
    have hmul_val : ∀ z : P.integers, (πO ^ m * z).1 = π ^ m * z.1 := fun _ ↦ rfl
    let incl : P.ResidueField →ₗ[k] LinearMap.ker proj :=
      { toFun := fun y ↦
          let x : P.integers := Classical.choose (Ideal.Quotient.mk_surjective y)
          ⟨Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * x), by
            rw [LinearMap.mem_ker]
            change Ideal.Quotient.mk (𝔪 ^ m) (πO ^ m * x) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_pow_iff]
            by_cases h0 : (πO ^ m * x).1 = 0
            · exact Or.inl h0
            · right
              have hx0 : x.1 ≠ 0 := right_ne_zero_of_mul (hmul_val x ▸ h0)
              rw [hmul_val, P.ord_mul (pow_ne_zero m hπ_ne) hx0, P.ord_pow, hπ, mul_one]
              have hx_ord := P.mem_integers_iff_ord_nonneg.mp x.2
              omega⟩
        map_add' := fun y₁ y₂ ↦ by
          apply Subtype.ext
          set x₁ := Classical.choose (Ideal.Quotient.mk_surjective y₁)
          set x₂ := Classical.choose (Ideal.Quotient.mk_surjective y₂)
          set x₁₂ := Classical.choose (Ideal.Quotient.mk_surjective (y₁ + y₂))
          have hx₁ : Ideal.Quotient.mk 𝔪 x₁ = y₁ :=
            Classical.choose_spec (Ideal.Quotient.mk_surjective y₁)
          have hx₂ : Ideal.Quotient.mk 𝔪 x₂ = y₂ :=
            Classical.choose_spec (Ideal.Quotient.mk_surjective y₂)
          have hx₁₂ : Ideal.Quotient.mk 𝔪 x₁₂ = y₁ + y₂ :=
            Classical.choose_spec (Ideal.Quotient.mk_surjective (y₁ + y₂))
          have hdiff : x₁₂ - (x₁ + x₂) ∈ 𝔪 := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hx₁₂, hx₁, hx₂]
            exact sub_self (y₁ + y₂ : P.ResidueField)
          change Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * x₁₂) =
            Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * x₁) +
              Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * x₂)
          rw [← map_add, ← mul_add, Ideal.Quotient.eq, ← mul_sub]
          dsimp only [𝔪]
          rw [mem_maximalIdeal_pow_iff]
          by_cases h0 : (πO ^ m * (x₁₂ - (x₁ + x₂))).1 = 0
          · exact Or.inl h0
          · right
            have hd0 : (x₁₂ - (x₁ + x₂)).1 ≠ 0 := right_ne_zero_of_mul (hmul_val _ ▸ h0)
            rw [hmul_val, P.ord_mul (pow_ne_zero m hπ_ne) hd0, P.ord_pow, hπ, mul_one]
            have hd_ord := ((mem_maximalIdeal_iff_ord_pos P _).mp hdiff).resolve_left hd0
            omega
        map_smul' := fun c y ↦ by
          apply Subtype.ext
          set x := Classical.choose (Ideal.Quotient.mk_surjective y)
          set cx := Classical.choose (Ideal.Quotient.mk_surjective (c • y))
          have hx : Ideal.Quotient.mk 𝔪 x = y :=
            Classical.choose_spec (Ideal.Quotient.mk_surjective y)
          have hcx : Ideal.Quotient.mk 𝔪 cx = c • y :=
            Classical.choose_spec (Ideal.Quotient.mk_surjective (c • y))
          have hdiff : cx - algebraMap k P.integers c * x ∈ 𝔪 := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hcx, hx, Algebra.smul_def]
            change algebraMap k P.ResidueField c * y - algebraMap k P.ResidueField c * y = 0
            exact sub_self _
          change Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * cx) =
            c • Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * x)
          have hsmul : c • Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * x) =
              Ideal.Quotient.mk (𝔪 ^ (m + 1)) (algebraMap k P.integers c * (πO ^ m * x)) := by
            rw [map_mul]; rfl
          rw [hsmul, Ideal.Quotient.eq, mul_left_comm (algebraMap k P.integers c), ← mul_sub]
          dsimp only [𝔪]
          rw [mem_maximalIdeal_pow_iff]
          by_cases h0 : (πO ^ m * (cx - algebraMap k P.integers c * x)).1 = 0
          · exact Or.inl h0
          · right
            have hd0 : (cx - algebraMap k P.integers c * x).1 ≠ 0 :=
              right_ne_zero_of_mul (hmul_val _ ▸ h0)
            rw [hmul_val, P.ord_mul (pow_ne_zero m hπ_ne) hd0, P.ord_pow, hπ, mul_one]
            have hd_ord := ((mem_maximalIdeal_iff_ord_pos P _).mp hdiff).resolve_left hd0
            omega }
    have hbij : Function.Bijective incl := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro y hy
        have hval := congrArg Subtype.val hy
        change Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * _) = 0 at hval
        set x := Classical.choose (Ideal.Quotient.mk_surjective y)
        have hx : Ideal.Quotient.mk 𝔪 x = y :=
          Classical.choose_spec (Ideal.Quotient.mk_surjective y)
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_pow_iff] at hval
        rw [← hx]
        change Ideal.Quotient.mk 𝔪 x = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_iff_ord_pos]
        by_cases hx0 : x.1 = 0
        · exact Or.inl hx0
        · right
          have hprod0 : (πO ^ m * x).1 ≠ 0 := by
            rw [hmul_val]; exact mul_ne_zero (pow_ne_zero m hπ_ne) hx0
          have hord := hval.resolve_left hprod0
          rw [hmul_val, P.ord_mul (pow_ne_zero m hπ_ne) hx0, P.ord_pow, hπ, mul_one] at hord
          omega
      · rintro ⟨q, hq⟩
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [LinearMap.mem_ker] at hq
        change Ideal.Quotient.mk (𝔪 ^ m) z = 0 at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_pow_iff] at hq
        by_cases hz0 : z.1 = 0
        · refine ⟨0, Subtype.ext ?_⟩
          rw [map_zero]
          change 0 = Ideal.Quotient.mk _ z
          rw [show z = 0 from Subtype.ext hz0, map_zero]
        · have hz_ord : (m : ℤ) ≤ P.ord z.1 := hq.resolve_left hz0
          have hq_int : z.1 / π ^ m ∈ P.integers := by
            rw [P.mem_integers_iff_ord_nonneg, P.ord_div hz0 (pow_ne_zero m hπ_ne), P.ord_pow,
              hπ, mul_one]
            omega
          let qO : P.integers := ⟨z.1 / π ^ m, hq_int⟩
          refine ⟨Ideal.Quotient.mk 𝔪 qO, Subtype.ext ?_⟩
          set x := Classical.choose (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk 𝔪 qO))
          have hx : Ideal.Quotient.mk 𝔪 x = Ideal.Quotient.mk 𝔪 qO :=
            Classical.choose_spec (Ideal.Quotient.mk_surjective _)
          have hdiff : x - qO ∈ 𝔪 := Ideal.Quotient.eq.mp hx
          have hz_eq : z = πO ^ m * qO := Subtype.ext (by
            rw [hmul_val]; change z.1 = π ^ m * (z.1 / π ^ m)
            rw [mul_div_cancel₀ _ (pow_ne_zero m hπ_ne)])
          change Ideal.Quotient.mk (𝔪 ^ (m + 1)) (πO ^ m * x) = Ideal.Quotient.mk (𝔪 ^ (m + 1)) z
          rw [hz_eq, Ideal.Quotient.eq, ← mul_sub]
          dsimp only [𝔪]
          rw [mem_maximalIdeal_pow_iff]
          by_cases h0 : (πO ^ m * (x - qO)).1 = 0
          · exact Or.inl h0
          · right
            have hd0 : (x - qO).1 ≠ 0 := right_ne_zero_of_mul (hmul_val _ ▸ h0)
            rw [hmul_val, P.ord_mul (pow_ne_zero m hπ_ne) hd0, P.ord_pow, hπ, mul_one]
            have hd_ord := ((mem_maximalIdeal_iff_ord_pos P _).mp hdiff).resolve_left hd0
            omega
    have _ : FiniteDimensional k (LinearMap.ker proj) :=
      (LinearEquiv.ofBijective incl hbij).finiteDimensional
    have hker_fr : Module.finrank k (LinearMap.ker proj) = P.degree := by
      rw [← (LinearEquiv.ofBijective incl hbij).finrank_eq, P.degree_eq_finrank]
    have _ : FiniteDimensional k ((P.integers ⧸ (𝔪 ^ (m + 1))) ⧸ LinearMap.ker proj) :=
      (LinearMap.quotKerEquivOfSurjective proj hsurj).symm.finiteDimensional
    have hfd_succ : FiniteDimensional k (P.integers ⧸ (𝔪 ^ (m + 1))) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker proj)
    have hrn := LinearMap.finrank_range_add_finrank_ker proj
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ih.2, hker_fr] at hrn
    exact ⟨hfd_succ, by rw [← hrn, Nat.succ_mul]⟩

/-- **Basepoint-freeness of canonical linear series**: for a function field `F / k` of positive
genus `g ≥ 1` with exact constants and a canonical divisor `W`, removing any place `P` strictly
lowers the Riemann--Roch dimension. -/
theorem dim_sub_place_lt_of_genus_pos {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hg : 1 ≤ genus k F) (P : Place k F) :
    Divisor.dim (W - WeilDivisor.ofPoint P) < Divisor.dim W := by
  classical
  have _ : FiniteDimensional k ↥(riemannRochSpace W) := finiteDimensional_riemannRochSpace hF W
  have hdim_le : Divisor.dim (W - WeilDivisor.ofPoint P) ≤ Divisor.dim W :=
    Divisor.dim_mono hF (sub_le_self W (WeilDivisor.ofPoint_nonneg P))
  by_contra hnot
  have hWdim : Divisor.dim W = genus k F := hW.dim_eq hF hex
  have hdim_eq : Divisor.dim (W - WeilDivisor.ofPoint P) = genus k F := by omega
  have hP_dim : Divisor.dim (WeilDivisor.ofPoint P) = P.degree + 1 := by
    have hRR := Divisor.isRiemannRochDivisor_iff.mp hW (WeilDivisor.ofPoint P)
    rw [hdim_eq, Divisor.degree_ofPoint] at hRR
    omega
  obtain ⟨π, hπu⟩ := P.exists_isUniformizer
  have hπ : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπu
  have hπ_ne : π ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hπ; omega
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have hmem_int : ∀ (n : ℕ) (f : riemannRochSpace ((n + 1 : ℕ) • WeilDivisor.ofPoint P)),
      π ^ (n + 1) * f.1 ∈ P.integers := by
    intro n f
    by_cases hf0 : f.1 = 0
    · rw [hf0, mul_zero]; exact P.integers.zero_mem
    · rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (pow_ne_zero (n + 1) hπ_ne) hf0, P.ord_pow,
        hπ, mul_one]
      have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp f.2 P
      simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hord
      omega
  let 𝔪 := IsLocalRing.maximalIdeal P.integers
  let ev : ∀ n : ℕ, riemannRochSpace ((n + 1 : ℕ) • WeilDivisor.ofPoint P) →ₗ[k] P.ResidueField :=
    fun n ↦
      { toFun := fun f ↦ Ideal.Quotient.mk 𝔪 ⟨π ^ (n + 1) * f.1, hmem_int n f⟩
        map_add' := fun f g ↦ by
          have h : (⟨π ^ (n + 1) * (f + g).1, hmem_int n (f + g)⟩ : P.integers) =
              ⟨π ^ (n + 1) * f.1, hmem_int n f⟩ + ⟨π ^ (n + 1) * g.1, hmem_int n g⟩ := by
            apply Subtype.ext; change π ^ (n + 1) * (f.1 + g.1) = _ + _; ring
          exact (congrArg (Ideal.Quotient.mk 𝔪) h).trans (map_add _ _ _)
        map_smul' := fun c f ↦ by
          have h : (⟨π ^ (n + 1) * (c • f).1, hmem_int n (c • f)⟩ : P.integers) =
              algebraMap k P.integers c * ⟨π ^ (n + 1) * f.1, hmem_int n f⟩ := by
            apply Subtype.ext
            change π ^ (n + 1) * (c • f.1) = algebraMap k F c * (π ^ (n + 1) * f.1)
            rw [Algebra.smul_def]; ring
          change Ideal.Quotient.mk 𝔪 _ = c • Ideal.Quotient.mk 𝔪 _
          rw [h, map_mul, Algebra.smul_def]; rfl }
  have hker_dim : ∀ n : ℕ, Module.finrank k (LinearMap.ker (ev n)) =
      Divisor.dim (n • WeilDivisor.ofPoint P) := by
    intro n
    have hle_div : n • WeilDivisor.ofPoint P ≤ (n + 1 : ℕ) • WeilDivisor.ofPoint P := by
      intro Q
      change (n • WeilDivisor.ofPoint P).coeff Q ≤ ((n + 1 : ℕ) • WeilDivisor.ofPoint P).coeff Q
      by_cases hQP : Q = P
      · subst Q
        simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self, mul_one]; omega
      · simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, le_refl]
    let incl : riemannRochSpace (n • WeilDivisor.ofPoint P) →ₗ[k] LinearMap.ker (ev n) :=
      { toFun := fun f ↦
          ⟨⟨f.1, riemannRochSpace_mono hle_div f.2⟩, by
            rw [LinearMap.mem_ker]
            change Ideal.Quotient.mk 𝔪 ⟨π ^ (n + 1) * f.1, _⟩ = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_iff_ord_pos]
            by_cases hf0 : f.1 = 0
            · left; simp [hf0]
            · right
              change 1 ≤ P.ord (π ^ (n + 1) * f.1)
              rw [P.ord_mul (pow_ne_zero _ hπ_ne) hf0, P.ord_pow, hπ, mul_one]
              have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp f.2 P
              simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hord
              omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hbij : Function.Bijective incl := by
      refine ⟨fun f g h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h), fun ⟨⟨f, hf⟩, hker⟩ ↦ ?_⟩
      have hf_n : f ∈ riemannRochSpace (n • WeilDivisor.ofPoint P) := by
        by_cases hf0 : f = 0
        · rw [hf0]; exact (riemannRochSpace _).zero_mem
        · rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
          intro Q
          by_cases hQP : Q = P
          · subst Q
            rw [LinearMap.mem_ker] at hker
            have hmem : (⟨π ^ (n + 1) * f, _⟩ : P.integers) ∈ 𝔪 :=
              Ideal.Quotient.eq_zero_iff_mem.mp hker
            have hord1 : 1 ≤ P.ord (π ^ (n + 1) * f) :=
              ((mem_maximalIdeal_iff_ord_pos P _).mp hmem).resolve_left
                (mul_ne_zero (pow_ne_zero _ hπ_ne) hf0)
            rw [P.ord_mul (pow_ne_zero _ hπ_ne) hf0, P.ord_pow, hπ, mul_one] at hord1
            simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
            omega
          · have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf Q
            simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_of_ne hQP,
              mul_zero] at hord ⊢
            exact hord
      exact ⟨⟨f, hf_n⟩, rfl⟩
    rw [Divisor.dim_def]
    exact (LinearEquiv.ofBijective incl hbij).finrank_eq.symm
  have hev0_surj : Function.Surjective (ev 0) := by
    have _ : FiniteDimensional k ↥(riemannRochSpace ((0 + 1 : ℕ) • WeilDivisor.ofPoint P)) :=
      finiteDimensional_riemannRochSpace hF _
    have hrn := LinearMap.finrank_range_add_finrank_ker (ev 0)
    have hker0 : Module.finrank k (LinearMap.ker (ev 0)) = 1 := by
      rw [hker_dim 0, zero_smul, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex]
    have hdom0 : Module.finrank k ↥(riemannRochSpace ((0 + 1 : ℕ) • WeilDivisor.ofPoint P)) =
        P.degree + 1 := by
      rw [zero_add, one_smul, ← Divisor.dim_def]; exact hP_dim
    have hdeg : Module.finrank k P.ResidueField = P.degree := P.degree_eq_finrank.symm
    have hrange_eq : Module.finrank k (LinearMap.range (ev 0)) =
        Module.finrank k P.ResidueField := by omega
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange_eq)
  obtain ⟨s, hs_ev⟩ := hev0_surj 1
  have hs_ne : s.1 ≠ 0 := by
    intro h0
    have h1 : ev 0 s = 0 := by
      change Ideal.Quotient.mk 𝔪 ⟨π ^ 1 * s.1, _⟩ = 0
      have : (⟨π ^ 1 * s.1, hmem_int 0 s⟩ : P.integers) = 0 := by
        apply Subtype.ext; simp [h0]
      rw [this, map_zero]
    rw [hs_ev] at h1
    exact one_ne_zero h1
  have hev_surj : ∀ n : ℕ, Function.Surjective (ev n) := by
    intro n y
    obtain ⟨f, hf⟩ := hev0_surj y
    have hsf_mem : s.1 ^ n * f.1 ∈ riemannRochSpace ((n + 1 : ℕ) • WeilDivisor.ofPoint P) := by
      by_cases hne : s.1 ^ n * f.1 = 0
      · rw [hne]; exact (riemannRochSpace _).zero_mem
      · rw [mem_riemannRochSpace_iff_neg_le_ord hne]
        intro Q
        have hf_ne : f.1 ≠ 0 := right_ne_zero_of_mul hne
        rw [Q.ord_mul (pow_ne_zero n hs_ne) hf_ne, Q.ord_pow]
        have hsQ := (mem_riemannRochSpace_iff_neg_le_ord hs_ne).mp s.2 Q
        have hfQ := (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp f.2 Q
        simp only [zero_add, one_smul, WeilDivisor.coeff_nsmul] at hsQ hfQ ⊢
        push_cast
        nlinarith
    refine ⟨⟨s.1 ^ n * f.1, hsf_mem⟩, ?_⟩
    change Ideal.Quotient.mk 𝔪 ⟨π ^ (n + 1) * (s.1 ^ n * f.1), _⟩ = y
    have heq : (⟨π ^ (n + 1) * (s.1 ^ n * f.1), hmem_int n ⟨s.1 ^ n * f.1, hsf_mem⟩⟩ : P.integers) =
        (⟨π ^ 1 * s.1, hmem_int 0 s⟩ : P.integers) ^ n * ⟨π ^ 1 * f.1, hmem_int 0 f⟩ := by
      apply Subtype.ext
      change π ^ (n + 1) * (s.1 ^ n * f.1) = (π ^ 1 * s.1) ^ n * (π ^ 1 * f.1)
      rw [mul_pow, pow_one, pow_succ]; ring
    rw [heq, map_mul, map_pow]
    change (ev 0 s) ^ n * ev 0 f = y
    rw [hs_ev, one_pow, one_mul, hf]
  have hdim_step : ∀ n : ℕ,
      Divisor.dim ((n + 1 : ℕ) • WeilDivisor.ofPoint P) =
        Divisor.dim (n • WeilDivisor.ofPoint P) + P.degree := by
    intro n
    have _ : FiniteDimensional k ↥(riemannRochSpace ((n + 1 : ℕ) • WeilDivisor.ofPoint P)) :=
      finiteDimensional_riemannRochSpace hF _
    have hrn := LinearMap.finrank_range_add_finrank_ker (ev n)
    rw [LinearMap.range_eq_top.mpr (hev_surj n), finrank_top, ← P.degree_eq_finrank,
      hker_dim n, ← Divisor.dim_def] at hrn
    omega
  have hdim_formula : ∀ n : ℕ, Divisor.dim (n • WeilDivisor.ofPoint P) = 1 + n * P.degree := by
    intro n
    induction n with
    | zero => simp [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex]
    | succ n ih => rw [hdim_step n, ih, Nat.succ_mul]; omega
  have hRR_big := Divisor.isRiemannRochDivisor_iff.mp hW ((2 * genus k F) • WeilDivisor.ofPoint P)
  have hdeg_pos : 1 ≤ P.degree := by rw [P.degree_eq_finrank]; exact Module.finrank_pos
  have hW_sub_neg : Divisor.degree (W - (2 * genus k F) • WeilDivisor.ofPoint P) < 0 := by
    rw [Divisor.degree_sub, hW.degree_eq hF hex, map_nsmul, Divisor.degree_ofPoint, nsmul_eq_mul]
    have : (2 * genus k F : ℤ) ≤ (2 * genus k F : ℤ) * (P.degree : ℤ) :=
      le_mul_of_one_le_right (by omega) (by exact_mod_cast hdeg_pos)
    push_cast at this ⊢
    omega
  have hdim_sub_zero : Divisor.dim (W - (2 * genus k F) • WeilDivisor.ofPoint P) = 0 :=
    dim_eq_zero_of_degree_lt_zero hF hW_sub_neg
  rw [hdim_formula (2 * genus k F), hdim_sub_zero, map_nsmul, Divisor.degree_ofPoint,
    nsmul_eq_mul] at hRR_big
  push_cast at hRR_big
  omega

/-- Over an infinite field `k`, every positive-genus function field `F / k` with exact constants
admits an effective canonical divisor whose support is disjoint from any given finite set `S` of
places. -/
theorem exists_effective_canonical_disjoint {k F : Type*} [Field k] [Infinite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 1 ≤ genus k F) (S : Finset (Place k F)) :
    ∃ K : Divisor k F, K.IsRiemannRochDivisor (genus k F) ∧ 0 ≤ K ∧ Disjoint K.support S := by
  classical
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have _ : FiniteDimensional k ↥(riemannRochSpace W) := finiteDimensional_riemannRochSpace hF W
  let sub : Place k F → Submodule k ↥(riemannRochSpace W) := fun P ↦
    Submodule.comap (riemannRochSpace W).subtype (riemannRochSpace (W - WeilDivisor.ofPoint P))
  have hproper : ∀ P ∈ S, sub P ≠ ⊤ := by
    intro P _ htop
    have hle : riemannRochSpace W ≤ riemannRochSpace (W - WeilDivisor.ofPoint P) := by
      intro x hx
      have hmem : (⟨x, hx⟩ : riemannRochSpace W) ∈ sub P := htop.symm ▸ Submodule.mem_top
      exact hmem
    have _ : FiniteDimensional k ↥(riemannRochSpace (W - WeilDivisor.ofPoint P)) :=
      finiteDimensional_riemannRochSpace hF _
    have hdim_le : Divisor.dim W ≤ Divisor.dim (W - WeilDivisor.ofPoint P) := by
      rw [Divisor.dim_def, Divisor.dim_def]
      exact Submodule.finrank_mono hle
    exact not_lt_of_ge hdim_le (dim_sub_place_lt_of_genus_pos hF hex hW hg P)
  have hS_ne : ∃ s : riemannRochSpace W, s.1 ≠ 0 ∧ ∀ P ∈ S, s ∉ sub P := by
    by_cases hS0 : S = ∅
    · subst hS0
      have hpos : 0 < Module.finrank k ↥(riemannRochSpace W) := by
        rw [← Divisor.dim_def, hW.dim_eq hF hex]
        omega
      obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      exact ⟨s, fun h ↦ hs (Subtype.ext h), by simp⟩
    · obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      obtain ⟨s, hs⟩ := exists_notMem_finset_submodules_of_infinite S sub hproper
      refine ⟨s, fun h0 ↦ hs P₀ hP₀ ?_, hs⟩
      change s.1 ∈ riemannRochSpace (W - WeilDivisor.ofPoint P₀)
      rw [h0]; exact (riemannRochSpace _).zero_mem
  obtain ⟨s, hs_ne, hs_not⟩ := hS_ne
  let K : Divisor k F := W + Divisor.principal hF (Units.mk0 s.1 hs_ne)
  have hlin : (Place.orderSystem hF).LinearlyEquivalent W K := by
    have h := (Place.orderSystem hF).linearlyEquivalent_add_principalDivisor W
      (Additive.ofMul (Units.mk0 s.1 hs_ne))
    rw [Divisor.principalDivisor_eq hF, toMul_ofMul] at h
    exact h.symm
  refine ⟨K, hW.of_linearlyEquivalent hF hlin, ?_, ?_⟩
  · intro P
    have hcoeff : K.coeff P = W.coeff P + P.ord s.1 := by
      simp [K, Divisor.coeff_principal]
    have hord := (mem_riemannRochSpace_iff_neg_le_ord hs_ne).mp s.2 P
    change 0 ≤ K.coeff P
    omega
  · rw [Finset.disjoint_left]
    intro P hPK hPS
    rw [WeilDivisor.mem_support_iff] at hPK
    have hcoeff : K.coeff P = W.coeff P + P.ord s.1 := by
      simp [K, Divisor.coeff_principal]
    have hge : 0 ≤ W.coeff P + P.ord s.1 := by
      have := (mem_riemannRochSpace_iff_neg_le_ord hs_ne).mp s.2 P; omega
    have hpos : 1 ≤ W.coeff P + P.ord s.1 := by rw [hcoeff] at hPK; omega
    refine hs_not P hPS ?_
    change s.1 ∈ riemannRochSpace (W - WeilDivisor.ofPoint P)
    rw [mem_riemannRochSpace_iff_neg_le_ord hs_ne]
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]; omega
    · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQP, sub_zero]
      exact (mem_riemannRochSpace_iff_neg_le_ord hs_ne).mp s.2 Q

/-- **Numerical characterization of canonical divisors**: on a function field `F / k` of positive
genus `g` with exact constants, any divisor `K` with `deg K ≤ 2g - 2` and `dim K ≥ g` is a
Riemann--Roch canonical divisor (of degree `2g - 2` and dimension `g`). -/
theorem isRiemannRochDivisor_of_le_deg_of_ge_dim {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {g : ℕ}
    (hg : genus k F = g) (hg1 : 1 ≤ g) {K : Divisor k F}
    (hdeg : K.degree ≤ 2 * (g : ℤ) - 2) (hdim : g ≤ Divisor.dim K) :
    K.IsRiemannRochDivisor g ∧ Divisor.dim K = g := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  rw [hg] at hW
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW K
  have hsub_pos : 1 ≤ Divisor.dim (W - K) := by omega
  have hsub_ne : ∃ u : riemannRochSpace (W - K), u.1 ≠ 0 := by
    have _ : FiniteDimensional k ↥(riemannRochSpace (W - K)) :=
      finiteDimensional_riemannRochSpace hF _
    have hpos : 0 < Module.finrank k ↥(riemannRochSpace (W - K)) := by
      rw [← Divisor.dim_def]; omega
    obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨u, fun h ↦ hu (Subtype.ext h)⟩
  obtain ⟨u, hu_ne⟩ := hsub_ne
  let W' : Divisor k F := W + Divisor.principal hF (Units.mk0 u.1 hu_ne)
  have hlin : (Place.orderSystem hF).LinearlyEquivalent W W' := by
    have h := (Place.orderSystem hF).linearlyEquivalent_add_principalDivisor W
      (Additive.ofMul (Units.mk0 u.1 hu_ne))
    rw [Divisor.principalDivisor_eq hF, toMul_ofMul] at h
    exact h.symm
  have hW' : W'.IsRiemannRochDivisor g := hW.of_linearlyEquivalent hF hlin
  have hW'g : W'.IsRiemannRochDivisor (genus k F) := hg.symm ▸ hW'
  have hKW' : K ≤ W' := by
    intro P
    have huP := (mem_riemannRochSpace_iff_neg_le_ord hu_ne).mp u.2 P
    rw [WeilDivisor.coeff_sub] at huP
    have hcoeff : W'.coeff P = W.coeff P + P.ord u.1 := by
      simp [W', Divisor.coeff_principal]
    change K.coeff P ≤ W'.coeff P
    omega
  have hKeq : K = W' := by
    by_contra hne
    have hexP : ∃ P : Place k F, K.coeff P < W'.coeff P := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hKW' fun P ↦ hall P)
    obtain ⟨P, hP⟩ := hexP
    have hle_sub : K ≤ W' - WeilDivisor.ofPoint P := by
      intro Q
      change K.coeff Q ≤ (W' - WeilDivisor.ofPoint P).coeff Q
      by_cases hQP : Q = P
      · subst hQP
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQP, sub_zero]
        exact hKW' Q
    have hdim_le : Divisor.dim K ≤ Divisor.dim (W' - WeilDivisor.ofPoint P) :=
      Divisor.dim_mono hF hle_sub
    have hlt := dim_sub_place_lt_of_genus_pos hF hex hW'g (by omega) P
    have hW'dim : Divisor.dim W' = g := by rw [hW'g.dim_eq hF hex, hg]
    omega
  rw [hKeq]
  exact ⟨hW', by rw [hW'g.dim_eq hF hex, hg]⟩

end CanonicalBasepointFree

end AlgebraicGeometry
