module

public import PaperLib.Algebra.LieSuperalgebra.SuperVirasoro
public import PaperLib.Algebra.LieSuperalgebra.LocalMaps

/-!
# Derivations of the N = 1 Super Virasoro and Centerless Super Virasoro Lie Superalgebras

Proves that every homogeneous (and hence every total) Lie superderivation of the `N = 1` super
Virasoro Lie superalgebra `SuperVirasoro K s` and its centerless quotient
`CenterlessSuperVirasoro K s` (`s ∈ {ramond, neveuSchwarz}`) over any commutative `ℚ`-algebra `K`
is inner, establishes the canonical Lie superalgebra equivalence between the central quotient of
`SuperVirasoro K s` and `CenterlessSuperVirasoro K s`, and deduces that every Lie superderivation
of the central quotient is inner. All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SuperEquiv.conj_innerSuperderivation`,
  `totalLieSuperderivationSubmodule_eq_inner_of_superEquiv`,
  `SuperVirasoro.quotientCenterEquiv`, `SuperVirasoro.quotientCenterEquiv_mk`.
- `CenterlessSuperVirasoro.exists_innerSuperderivation_eq_even`,
  `CenterlessSuperVirasoro.exists_innerSuperderivation_eq_odd`,
  `CenterlessSuperVirasoro.totalLieSuperderivationSubmodule_eq_inner`,
  `CenterlessSuperVirasoro.exists_innerSuperderivation_eq_of_mem_total`.
- `SuperVirasoro.exists_innerSuperderivation_eq_even`,
  `SuperVirasoro.exists_innerSuperderivation_eq_odd`,
  `SuperVirasoro.totalLieSuperderivationSubmodule_eq_inner`,
  `SuperVirasoro.exists_innerSuperderivation_eq_of_mem_total`,
  `SuperVirasoro.quotient_totalLieSuperderivationSubmodule_eq_inner`.
- `SuperVirasoro.innerSuperderivation_L_one_ramond_ne_zero`,
  `SuperVirasoro.not_isLieSuperderivation_id`.
-/

public section

namespace LieSuperalgebra

open Superalgebra
open PaperLib.LieSuperalgebra

/-! ### 1. Transport Along `SuperEquiv` and the Canonical Central Quotient Equivalence -/

section Transport

private lemma map_units_smul {M N F : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma isLieSuperderivation_inner {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {d : ZMod 2} {x : L} (hx : x ∈ ℒ d) :
    IsLieSuperderivation ℒ d (innerSuperderivation ℒ x) := by
  rw [innerSuperderivation_def]
  exact isLieSuperderivation_bracket ℒ hx

private lemma isLieSuperderivation_conj {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (φ : SuperEquiv R ℒ₁ ℒ₂) {d : ZMod 2}
    {D : L₁ →ₗ[R] L₁} (hD : IsLieSuperderivation ℒ₁ d D) :
    IsLieSuperderivation ℒ₂ d (φ.toLinearEquiv.conj D) := by
  rw [isLieSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i y hy ↦ ?_, fun i y hy z ↦ ?_⟩
  · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← SuperEquiv.toLinearEquiv_symm, SuperEquiv.coe_toLinearEquiv]
    exact φ.map_mem (hD.map_mem (φ.symm.map_mem hy))
  · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← SuperEquiv.toLinearEquiv_symm, SuperEquiv.coe_toLinearEquiv]
    rw [φ.symm.map_bracket, hD.leibniz (φ.symm.map_mem hy) (φ.symm z), map_add,
      map_units_smul φ, φ.map_bracket, φ.map_bracket, φ.apply_symm_apply, φ.apply_symm_apply]

/-- Conjugating an inner superderivation by a `SuperEquiv` yields the inner superderivation
of the image element. -/
theorem SuperEquiv.conj_innerSuperderivation {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (φ : SuperEquiv R ℒ₁ ℒ₂) (x : L₁) :
    φ.toLinearEquiv.conj (innerSuperderivation ℒ₁ x) = innerSuperderivation ℒ₂ (φ x) :=
  LinearMap.ext fun y ↦ by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← SuperEquiv.toLinearEquiv_symm, SuperEquiv.coe_toLinearEquiv,
      innerSuperderivation_apply, φ.map_bracket, φ.apply_symm_apply]

/-- If every total Lie superderivation of `ℒ₂` is inner and `φ : SuperEquiv R ℒ₁ ℒ₂`, then
every total Lie superderivation of `ℒ₁` is inner. -/
theorem totalLieSuperderivationSubmodule_eq_inner_of_superEquiv {R L₁ L₂ : Type*} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (φ : SuperEquiv R ℒ₁ ℒ₂)
    (h : totalLieSuperderivationSubmodule ℒ₂ = innerSuperderivationSubmodule ℒ₂) :
    totalLieSuperderivationSubmodule ℒ₁ = innerSuperderivationSubmodule ℒ₁ := by
  refine le_antisymm (fun D hD ↦ ?_) (innerSuperderivationSubmodule_le_total ℒ₁)
  obtain ⟨D₀, D₁, h₀, h₁, rfl⟩ := (mem_totalLieSuperderivationSubmodule_iff ℒ₁).mp hD
  have hconj : φ.toLinearEquiv.conj (D₀ + D₁) ∈ totalLieSuperderivationSubmodule ℒ₂ := by
    rw [map_add]
    exact (mem_totalLieSuperderivationSubmodule_iff ℒ₂).mpr
      ⟨_, _, isLieSuperderivation_conj φ h₀, isLieSuperderivation_conj φ h₁, rfl⟩
  rw [h, mem_innerSuperderivationSubmodule_iff] at hconj
  obtain ⟨y, hy⟩ := hconj
  refine (mem_innerSuperderivationSubmodule_iff ℒ₁).mpr ⟨φ.symm y, ?_⟩
  apply φ.toLinearEquiv.conj.injective; rw [φ.conj_innerSuperderivation, φ.apply_symm_apply, hy]

end Transport

namespace SuperVirasoro

open PaperLib.LieSuperalgebra.SuperVirasoro

/-- Canonical Lie superalgebra equivalence from the central quotient of `SuperVirasoro K s`
to `CenterlessSuperVirasoro K s`. -/
noncomputable def quotientCenterEquiv (K : Type*) [CommRing K] [Algebra ℚ K] (s : Sector) :
    let _ := decompositionQuotientGrading (SuperVirasoro.grading K s)
      (isGradedIdeal_centerSubmodule (SuperVirasoro.grading K s)).isGradedSubmodule
    let _ := quotientLieSuperalgebra (SuperVirasoro.grading K s)
      (isGradedIdeal_centerSubmodule (SuperVirasoro.grading K s))
    SuperEquiv K
      (quotientGrading (SuperVirasoro.grading K s) (centerSubmodule (SuperVirasoro.grading K s)))
      (CenterlessSuperVirasoro.grading K s) :=
  let I := centerSubmodule (SuperVirasoro.grading K s)
  let _ := decompositionQuotientGrading (SuperVirasoro.grading K s)
    (isGradedIdeal_centerSubmodule (SuperVirasoro.grading K s)).isGradedSubmodule
  let _ := quotientLieSuperalgebra (SuperVirasoro.grading K s)
    (isGradedIdeal_centerSubmodule (SuperVirasoro.grading K s))
  let q : (SuperVirasoro K s ⧸ I) →ₗ[K] CenterlessSuperVirasoro K s :=
    I.liftQ (toCenterless K s) (le_of_eq (ker_toCenterless K s).symm)
  { toLinearEquiv := LinearEquiv.ofBijective q
      ⟨LinearMap.ker_eq_bot.mp
          (Submodule.ker_liftQ_eq_bot' I (toCenterless K s) (ker_toCenterless K s).symm),
        LinearMap.range_eq_top.mp (by
          rw [Submodule.range_liftQ, LinearMap.range_eq_top]; exact toCenterless_surjective K s)⟩
    map_mem' := fun {i z} hz ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_quotientGrading_iff.mp hz
      change q (Submodule.Quotient.mk x) ∈ CenterlessSuperVirasoro.grading K s i
      rw [Submodule.liftQ_apply]; exact toCenterless_mem_grading hx
    map_bracket' := fun u v ↦ Submodule.Quotient.induction_on I u fun x ↦
      Submodule.Quotient.induction_on I v fun y ↦ by
        change q ((quotientLieSuperalgebra (SuperVirasoro.grading K s)
          (isGradedIdeal_centerSubmodule (SuperVirasoro.grading K s))).bracket
            (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) =
          bracket (CenterlessSuperVirasoro.grading K s)
            (q (Submodule.Quotient.mk x)) (q (Submodule.Quotient.mk y))
        rw [quotientLieSuperalgebra_bracket_mk, Submodule.liftQ_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, map_bracket] }

/-- Evaluation of `quotientCenterEquiv K s` on coset representatives. -/
@[simp] theorem quotientCenterEquiv_mk (K : Type*) [CommRing K] [Algebra ℚ K]
    (s : Sector) (x : SuperVirasoro K s) :
    let _ := decompositionQuotientGrading (SuperVirasoro.grading K s)
      (isGradedIdeal_centerSubmodule (SuperVirasoro.grading K s)).isGradedSubmodule
    let _ := quotientLieSuperalgebra (SuperVirasoro.grading K s)
      (isGradedIdeal_centerSubmodule (SuperVirasoro.grading K s))
    quotientCenterEquiv K s (Submodule.Quotient.mk x) = toCenterless K s x := by rfl

end SuperVirasoro

/-! ### 2. Derivations of `CenterlessSuperVirasoro K s` -/

namespace CenterlessSuperVirasoro

open PaperLib.LieSuperalgebra.CenterlessSuperVirasoro

section CommRingHelpers

variable {K : Type*} [CommRing K] {s : SuperVirasoro.Sector}

private lemma sum_finsupp_apply {ι : Type*} (t : Finset ι) (f : ι → ℤ →₀ K) (a : ℤ) :
    (∑ i ∈ t, f i) a = ∑ i ∈ t, f i a :=
  map_sum (Finsupp.lapply (R := K) a) f t

private lemma even_finset_sum {ι : Type*} (t : Finset ι)
    (g : ι → CenterlessSuperVirasoro K s) :
    (∑ i ∈ t, g i).even = ∑ i ∈ t, (g i).even :=
  map_sum (⟨⟨even, rfl⟩, fun _ _ ↦ rfl⟩ : CenterlessSuperVirasoro K s →+ (ℤ →₀ K)) g t

private lemma odd_finset_sum {ι : Type*} (t : Finset ι)
    (g : ι → CenterlessSuperVirasoro K s) :
    (∑ i ∈ t, g i).odd = ∑ i ∈ t, (g i).odd :=
  map_sum (⟨⟨odd, rfl⟩, fun _ _ ↦ rfl⟩ : CenterlessSuperVirasoro K s →+ (ℤ →₀ K)) g t

private lemma eq_sum (y : CenterlessSuperVirasoro K s) :
    y = y.even.sum (fun m r ↦ r • L K s m) + y.odd.sum (fun i r ↦ r • G K s i) := by
  refine CenterlessSuperVirasoro.ext ?_ ?_
  · rw [add_even, Finsupp.sum, Finsupp.sum, even_finset_sum, even_finset_sum,
      Finset.sum_eq_zero (s := y.odd.support) (fun _ _ ↦ by simp), add_zero]
    simpa [Finsupp.sum, Finsupp.smul_single] using (Finsupp.sum_single y.even).symm
  · rw [add_odd, Finsupp.sum, Finsupp.sum, odd_finset_sum, odd_finset_sum,
      Finset.sum_eq_zero (s := y.even.support) (fun _ _ ↦ by simp), zero_add]
    simpa [Finsupp.sum, Finsupp.smul_single] using (Finsupp.sum_single y.odd).symm

private lemma even_eq_smul_L_of_mem_zero {y : CenterlessSuperVirasoro K s}
    (hy : y ∈ grading K s 0) (m : ℤ) (hm : ∀ k : ℤ, k ≠ m → y.even k = 0) :
    y = y.even m • L K s m := by
  refine CenterlessSuperVirasoro.ext (Finsupp.ext fun k ↦ ?_)
    (by simp [mem_grading_zero_iff.mp hy])
  by_cases hkm : k = m
  · subst hkm; simp
  · simp [hm k hkm, Ne.symm hkm]

private lemma odd_eq_smul_G_of_mem_one {y : CenterlessSuperVirasoro K s}
    (hy : y ∈ grading K s 1) (i : ℤ) (hi : ∀ j : ℤ, j ≠ i → y.odd j = 0) :
    y = y.odd i • G K s i := by
  refine CenterlessSuperVirasoro.ext (by simp [mem_grading_one_iff.mp hy])
    (Finsupp.ext fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simp
  · simp [hi j hji, Ne.symm hji]

private lemma neveuSchwarz_oddIndex_ne_int (i m : ℤ) :
    SuperVirasoro.Sector.neveuSchwarz.oddIndex i ≠ (m : ℚ) := by
  rw [SuperVirasoro.Sector.oddIndex_neveuSchwarz]; intro h
  have : (2 * i + 1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (2 * i + 1 : ℚ) = 2 * m)
  omega

private lemma neveuSchwarz_oddIndex_ne_zero (i : ℤ) :
    SuperVirasoro.Sector.neveuSchwarz.oddIndex i ≠ 0 := by
  simpa using neveuSchwarz_oddIndex_ne_int i 0

private lemma linear_seq_of_add_rel (a : ℤ → K)
    (h : ∀ m n : ℤ, m ≠ n → a (m + n) = a m + a n) (m : ℤ) : a m = (m : K) * a 1 := by
  have h1n1 : a 0 = a 1 + a (-1) := by simpa using h 1 (-1) (by omega)
  have h2n2 : a 0 = a 2 + a (-2) := by simpa using h 2 (-2) (by omega)
  have h1n2 : a (-1) = a 1 + a (-2) := by simpa using h 1 (-2) (by omega)
  have hn12 : a 1 = a (-1) + a 2 := by simpa using h (-1) 2 (by omega)
  have hsum2 : a (-2) + a 2 = 0 := add_eq_left.mp (by
    calc a (-1) + a 1 + (a (-2) + a 2) = (a 1 + a (-2)) + (a (-1) + a 2) := by ring
      _ = a (-1) + a 1 := (congrArg₂ (· + ·) h1n2 hn12).symm)
  have h0 : a 0 = 0 := by rw [h2n2, add_comm, hsum2]
  have hn1 : a (-1) = -a 1 := eq_neg_of_add_eq_zero_right (by rw [← h1n1, h0])
  have h2 : a 2 = (2 : K) * a 1 := by
    calc a 2 = (a (-1) + a 2) - a (-1) := by ring
      _ = (2 : K) * a 1 := by rw [← hn12, hn1]; ring
  have hn2 : a (-2) = -(2 : K) * a 1 := by rw [eq_neg_of_add_eq_zero_left hsum2, h2]; ring
  have hboth : ∀ n : ℕ, a (n : ℤ) = (n : K) * a 1 ∧ a (-(n : ℤ)) = -((n : K) * a 1) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | n
      · simp [h0]
      · simp [hn1]
      · simp [h2, hn2]
      · have hp := h 1 ((n + 2 : ℕ) : ℤ) (by omega)
        have hm := h (-1) (-((n + 2 : ℕ) : ℤ)) (by omega)
        rw [show (1 : ℤ) + ((n + 2 : ℕ) : ℤ) = ((n + 3 : ℕ) : ℤ) by omega] at hp
        rw [show (-1 : ℤ) + -((n + 2 : ℕ) : ℤ) = -((n + 3 : ℕ) : ℤ) by omega] at hm
        rw [show (n + 1 + 1 + 1 : ℕ) = n + 3 by omega]
        exact ⟨by rw [hp, (ih (n + 2) (by omega)).1]; push_cast; ring,
          by rw [hm, hn1, (ih (n + 2) (by omega)).2]; push_cast; ring⟩
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩ <;> simp [hboth n]

end CommRingHelpers

section AlgebraHelpers

variable {K : Type*} [CommRing K] [Algebra ℚ K] {s : SuperVirasoro.Sector}

private lemma eq_zero_of_rat_mul {q : ℚ} (hq : q ≠ 0) {a : K}
    (h : algebraMap ℚ K q * a = 0) : a = 0 := by
  have h1 := congrArg (algebraMap ℚ K q⁻¹ * ·) h
  rwa [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1

private lemma rat_sub_mul_eq_zero {p q : ℚ} {a : K}
    (h : algebraMap ℚ K (-p) * a = algebraMap ℚ K (-q) * a) :
    algebraMap ℚ K (p - q) * a = 0 := by
  rw [map_neg, map_neg, neg_mul, neg_mul, neg_inj] at h
  rw [map_sub, sub_mul, h, sub_self]

private lemma inv_rat_smul_rat_smul {M : Type*} [AddCommGroup M] [Module K M]
    {q : ℚ} (hq : q ≠ 0) (v : M) : algebraMap ℚ K q⁻¹ • (algebraMap ℚ K q • v) = v := by
  rw [smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul]

private lemma rat_inv_mul_rat_cancel {q : ℚ} (hq : q ≠ 0) (a : K) :
    (algebraMap ℚ K q⁻¹ * a) * algebraMap ℚ K q = a := by
  rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]

private lemma even_bracket_L_zero (y : CenterlessSuperVirasoro K s) (m : ℤ) :
    (bracket (grading K s) (L K s 0) y).even m = algebraMap ℚ K (-m : ℚ) * y.even m :=
  let π : CenterlessSuperVirasoro K s →ₗ[K] K :=
    ⟨⟨fun v ↦ v.even m, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hπ (v : CenterlessSuperVirasoro K s) : π v = v.even m := rfl
  LinearMap.congr_fun (linearMap_ext (f := π.comp (bracket (grading K s) (L K s 0)))
    (g := algebraMap ℚ K (-m : ℚ) • π) (fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, bracket_L_L, zero_sub, zero_add,
        ← Int.cast_smul_eq_zsmul K, hπ, smul_even, L_even, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply]
      split_ifs with h <;> simp [h, map_neg]) fun _ ↦ by simp [hπ]) y

private lemma odd_bracket_L_zero (y : CenterlessSuperVirasoro K s) (i : ℤ) :
    (bracket (grading K s) (L K s 0) y).odd i = algebraMap ℚ K (-s.oddIndex i) * y.odd i :=
  let π : CenterlessSuperVirasoro K s →ₗ[K] K :=
    ⟨⟨fun v ↦ v.odd i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hπ (v : CenterlessSuperVirasoro K s) : π v = v.odd i := rfl
  LinearMap.congr_fun (linearMap_ext (f := π.comp (bracket (grading K s) (L K s 0)))
    (g := algebraMap ℚ K (-s.oddIndex i) • π)
    (fun _ ↦ by simp [hπ, ← Int.cast_smul_eq_zsmul K]) fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, bracket_L_G, Int.cast_zero,
        zero_div, zero_sub, zero_add, hπ, smul_odd, G_odd, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply]
      split_ifs with h <;> simp [h, map_neg]) y

private lemma odd_zero_bracket_G_zero_ramond (y : CenterlessSuperVirasoro K .ramond)
    (hy : y ∈ grading K .ramond 0) :
    (bracket (grading K .ramond) y (G K .ramond 0)).odd 0 = 0 := by
  have hy_sum : y = y.even.sum (fun m r ↦ r • L K .ramond m) := by
    conv_lhs => rw [eq_sum y, mem_grading_zero_iff.mp hy, Finsupp.sum_zero_index, add_zero]
  rw [hy_sum, Finsupp.sum, map_sum, LinearMap.sum_apply, odd_finset_sum, sum_finsupp_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, bracket_L_G, add_zero, smul_odd, G_odd,
    Finsupp.smul_apply, smul_eq_mul]
  if hm : m = 0 then simp [hm] else simp [Ne.symm hm]

end AlgebraHelpers

section Derivations

variable {K : Type*} [CommRing K] [Algebra ℚ K] {s : SuperVirasoro.Sector}

/-- Every even Lie superderivation of `CenterlessSuperVirasoro K s` is inner, realized by an
even element. -/
theorem exists_innerSuperderivation_eq_even
    {D : CenterlessSuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s}
    (hD : IsLieSuperderivation (grading K s) 0 D) :
    ∃ x ∈ grading K s 0, innerSuperderivation (grading K s) x = D := by
  let x₁ : CenterlessSuperVirasoro K s :=
    (D (L K s 0)).even.sum fun k c ↦
      if k = 0 then 0 else (algebraMap ℚ K (k : ℚ)⁻¹ * c) • L K s k
  have hx₁ : x₁ ∈ grading K s 0 := by
    rw [mem_grading_zero_iff]; dsimp [x₁]; rw [Finsupp.sum, odd_finset_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp
  let D₁ : CenterlessSuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s :=
    D - innerSuperderivation (grading K s) x₁
  have hD₁ : IsLieSuperderivation (grading K s) 0 D₁ :=
    hD.sub (isLieSuperderivation_inner (grading K s) hx₁)
  have hD₁_L0 : D₁ (L K s 0) = (D₁ (L K s 0)).even 0 • L K s 0 := by
    refine even_eq_smul_L_of_mem_zero
      (by simpa only [zero_add] using hD₁.map_mem (L_mem_grading_zero 0)) 0 fun n hn ↦ ?_
    have hbr : (bracket (grading K s) x₁ (L K s 0)).even n = (D (L K s 0)).even n := by
      dsimp [x₁]
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply, even_finset_sum, sum_finsupp_apply,
        Finset.sum_eq_single n]
      · simp only [hn, ↓reduceIte, map_smul, LinearMap.smul_apply, bracket_L_L, sub_zero,
          add_zero, ← Int.cast_smul_eq_zsmul K, smul_even, L_even, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
        rw [← map_intCast (algebraMap ℚ K) n, rat_inv_mul_rat_cancel (Int.cast_ne_zero.mpr hn)]
      · intro k _ hkn; split_ifs <;> simp [← Int.cast_smul_eq_zsmul K, hkn]
      · intro hmem; split_ifs <;> simp [Finsupp.notMem_support_iff.mp hmem]
    simp only [D₁, LinearMap.sub_apply, sub_even, Finsupp.sub_apply, innerSuperderivation_apply,
      hbr, sub_self]
  let a (m : ℤ) : K := (D₁ (L K s m)).even m
  have hD₁_Lm : ∀ m : ℤ, D₁ (L K s m) = a m • L K s m := fun m ↦ by
    refine even_eq_smul_L_of_mem_zero
      (by simpa only [zero_add] using hD₁.map_mem (L_mem_grading_zero m)) m fun k hkm ↦ ?_
    have hleib := hD₁.leibniz (L_mem_grading_zero 0) (L K s m)
    rw [bracket_L_L, zero_sub, zero_add, ← Int.cast_smul_eq_zsmul K, map_smul, hD₁_L0,
      map_smul (bracket (grading K s)), LinearMap.smul_apply, bracket_L_L, zero_sub, zero_add,
      ← Int.cast_smul_eq_zsmul K, smul_comm ((D₁ (L K s 0)).even 0), koszulSign_zero_left,
      one_smul] at hleib
    have hev := congrArg (fun v : CenterlessSuperVirasoro K s ↦ v.even k) hleib
    simp only [add_even, smul_even, L_even, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hkm, mul_zero, zero_add, even_bracket_L_zero,
      smul_eq_mul] at hev
    rw [← map_intCast (algebraMap ℚ K) (-m), Int.cast_neg] at hev
    exact eq_zero_of_rat_mul (show (m - k : ℚ) ≠ 0 by exact_mod_cast sub_ne_zero.mpr hkm.symm)
      (rat_sub_mul_eq_zero hev)
  let b (i : ℤ) : K := (D₁ (G K s i)).odd i
  have hD₁_Gi : ∀ i : ℤ, D₁ (G K s i) = b i • G K s i := fun i ↦ by
    refine odd_eq_smul_G_of_mem_one
      (by simpa only [add_zero] using hD₁.map_mem (G_mem_grading_one i)) i fun j hji ↦ ?_
    have hleib := hD₁.leibniz (L_mem_grading_zero 0) (G K s i)
    rw [bracket_L_G, Int.cast_zero, zero_div, zero_sub, zero_add, map_smul, hD₁_L0,
      map_smul (bracket (grading K s)), LinearMap.smul_apply, bracket_L_G, Int.cast_zero,
      zero_div, zero_sub, zero_add, smul_comm ((D₁ (L K s 0)).even 0), koszulSign_zero_left,
      one_smul] at hleib
    have hod := congrArg (fun v : CenterlessSuperVirasoro K s ↦ v.odd j) hleib
    simp only [add_odd, smul_odd, G_odd, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hji, mul_zero, zero_add, odd_bracket_L_zero,
      smul_eq_mul] at hod
    refine eq_zero_of_rat_mul (show s.oddIndex i - s.oddIndex j ≠ 0 by
      rw [SuperVirasoro.Sector.oddIndex_def, SuperVirasoro.Sector.oddIndex_def]
      intro h; exact hji.symm (by exact_mod_cast (by linarith : (i : ℚ) = j)))
      (rat_sub_mul_eq_zero hod)
  have ha_all : ∀ m : ℤ, a m = (m : K) * a 1 := linear_seq_of_add_rel a fun m n hmn ↦ by
    have hleib := hD₁.leibniz (L_mem_grading_zero m) (L K s n)
    rw [bracket_L_L, ← Int.cast_smul_eq_zsmul K, map_smul, hD₁_Lm, hD₁_Lm, hD₁_Lm,
      koszulSign_zero_left, one_smul, map_smul (bracket (grading K s)), LinearMap.smul_apply,
      map_smul, bracket_L_L, ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul,
      smul_smul] at hleib
    have hev := congrArg (fun v : CenterlessSuperVirasoro K s ↦ v.even (m + n)) hleib
    simp only [add_even, smul_even, L_even, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hev
    refine sub_eq_zero.mp (eq_zero_of_rat_mul
      (show (m - n : ℚ) ≠ 0 by exact_mod_cast sub_ne_zero.mpr hmn) ?_)
    rw [map_sub, map_intCast, map_intCast, mul_sub, sub_eq_zero, ← Int.cast_sub, hev]; ring
  let x₂ : CenterlessSuperVirasoro K s := (-a 1) • L K s 0
  have hx₂ : x₂ ∈ grading K s 0 := Submodule.smul_mem _ _ (L_mem_grading_zero 0)
  let D₂ : CenterlessSuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s :=
    D₁ - innerSuperderivation (grading K s) x₂
  have hD₂ : IsLieSuperderivation (grading K s) 0 D₂ :=
    hD₁.sub (isLieSuperderivation_inner (grading K s) hx₂)
  have hD₂_L : ∀ m : ℤ, D₂ (L K s m) = 0 := fun m ↦ by
    dsimp only [D₂]
    rw [LinearMap.sub_apply, innerSuperderivation_apply, map_smul, LinearMap.smul_apply,
      bracket_L_L, zero_sub, zero_add, hD₁_Lm, ha_all, ← Int.cast_smul_eq_zsmul K, smul_smul,
      Int.cast_neg, neg_mul_neg, mul_comm (a 1), sub_self]
  let c (i : ℤ) : K := (D₂ (G K s i)).odd i
  have hD₂_G : ∀ i : ℤ, D₂ (G K s i) = c i • G K s i := fun i ↦
    odd_eq_smul_G_of_mem_one (by simpa only [add_zero] using hD₂.map_mem (G_mem_grading_one i))
      i fun j hji ↦ by simp [D₂, x₂, innerSuperderivation_apply, hD₁_Gi, Ne.symm hji]
  have hc_rel : ∀ m i : ℤ, (m : ℚ) / 2 - s.oddIndex i ≠ 0 → c (m + i) = c i := fun m i hq ↦ by
    have hleib := hD₂.leibniz (L_mem_grading_zero m) (G K s i)
    rw [hD₂_L, map_zero, LinearMap.zero_apply, zero_add, koszulSign_zero_left, one_smul,
      bracket_L_G, map_smul, hD₂_G, hD₂_G, map_smul, bracket_L_G, smul_comm (c i)] at hleib
    have hod := congrArg (fun v : CenterlessSuperVirasoro K s ↦ v.odd (m + i)) hleib
    simp only [smul_odd, G_odd, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hod
    refine sub_eq_zero.mp (eq_zero_of_rat_mul hq ?_)
    rw [mul_sub, sub_eq_zero, hod]
  have hc_step : ∀ i : ℤ, c (i + 1) = c i := fun i ↦ by
    by_cases h1 : (1 : ℚ) / 2 - s.oddIndex i = 0
    · have hs12 : s.oddIndex i = 1 / 2 := by linarith
      have hc2 := hc_rel 2 i (by rw [hs12]; norm_num)
      have hc3 := hc_rel 1 (1 + i) (by rw [SuperVirasoro.Sector.oddIndex_add, hs12]; norm_num)
      rw [show (1 : ℤ) + (1 + i) = 2 + i by omega] at hc3; rw [add_comm i 1, ← hc3, hc2]
    · simpa [add_comm] using hc_rel 1 i (by simpa using h1)
  have hc_all : ∀ i : ℤ, c i = c 0 := fun i ↦ by
    induction i using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hc_step, ih]
    | pred k ih => rw [← ih, ← hc_step, sub_add_cancel]
  have hc_zero : c 0 = 0 := by
    have hleib := hD₂.leibniz (G_mem_grading_one 0) (G K s (s.negOddIndex 0))
    have hsum : 0 + s.negOddIndex 0 + s.twiceShift = 0 :=
      (s.add_add_twiceShift_eq_zero_iff 0 _).mpr rfl
    rw [bracket_G_G, hsum, map_smul, hD₂_L, smul_zero, hD₂_G, hD₂_G, hc_all (s.negOddIndex 0),
      koszulSign_zero_left, one_smul, map_smul (bracket (grading K s)), LinearMap.smul_apply,
      map_smul, bracket_G_G, hsum] at hleib
    have hev := congrArg (fun v : CenterlessSuperVirasoro K s ↦ v.even 0) hleib
    simp only [zero_even, add_even, smul_even, L_even, Finsupp.zero_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hev
    refine eq_zero_of_rat_mul (by norm_num : (4 : ℚ) ≠ 0) ?_
    rw [map_ofNat, show (4 : K) * c 0 = c 0 * 2 + c 0 * 2 by ring, ← hev]
  have hD₂_zero : D₂ = 0 :=
    linearMap_ext hD₂_L fun i ↦ by rw [hD₂_G, hc_all, hc_zero, zero_smul]; rfl
  refine ⟨x₁ + x₂, add_mem hx₁ hx₂, (sub_eq_zero.mp ?_).symm⟩
  rw [innerSuperderivation_def, map_add, ← innerSuperderivation_def,
    ← innerSuperderivation_def, ← sub_sub]; exact hD₂_zero

/-- Every odd Lie superderivation of `CenterlessSuperVirasoro K s` is inner, realized by an
odd element. -/
theorem exists_innerSuperderivation_eq_odd
    {D : CenterlessSuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s}
    (hD : IsLieSuperderivation (grading K s) 1 D) :
    ∃ x ∈ grading K s 1, innerSuperderivation (grading K s) x = D := by
  let x₁ : CenterlessSuperVirasoro K s :=
    (D (L K s 0)).odd.sum fun i c ↦
      if s.oddIndex i = 0 then 0 else (algebraMap ℚ K (s.oddIndex i)⁻¹ * c) • G K s i
  have hx₁ : x₁ ∈ grading K s 1 := by
    rw [mem_grading_one_iff]; dsimp [x₁]; rw [Finsupp.sum, even_finset_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp
  let D₁ : CenterlessSuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s :=
    D - innerSuperderivation (grading K s) x₁
  have hD₁ : IsLieSuperderivation (grading K s) 1 D₁ :=
    hD.sub (isLieSuperderivation_inner (grading K s) hx₁)
  have hD₁_L0_odd : ∀ j : ℤ, s.oddIndex j ≠ 0 → (D₁ (L K s 0)).odd j = 0 := fun j hj ↦ by
    have hbr : (bracket (grading K s) x₁ (L K s 0)).odd j = (D (L K s 0)).odd j := by
      dsimp [x₁]
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply, odd_finset_sum, sum_finsupp_apply,
        Finset.sum_eq_single j]
      · simp only [hj, ↓reduceIte, map_smul, LinearMap.smul_apply, bracket_G_L, Int.cast_zero,
          zero_div, zero_sub, zero_add, map_neg, neg_neg, smul_odd, G_odd, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
        exact rat_inv_mul_rat_cancel hj ((D (L K s 0)).odd j)
      · intro i _ hij; split_ifs <;> simp [hij]
      · intro hmem; split_ifs <;> simp [Finsupp.notMem_support_iff.mp hmem]
    simp only [D₁, LinearMap.sub_apply, sub_odd, Finsupp.sub_apply, innerSuperderivation_apply,
      hbr, sub_self]
  have hD₁_L0 : D₁ (L K s 0) = 0 := by
    cases s with
    | neveuSchwarz =>
      refine CenterlessSuperVirasoro.ext
        (mem_grading_one_iff.mp (by simpa using hD₁.map_mem (L_mem_grading_zero 0)))
        (Finsupp.ext fun j ↦ hD₁_L0_odd j (neveuSchwarz_oddIndex_ne_zero j))
    | ramond =>
      let c₀ : K := (D₁ (L K .ramond 0)).odd 0
      have hc₀_form : D₁ (L K .ramond 0) = c₀ • G K .ramond 0 :=
        odd_eq_smul_G_of_mem_one (by simpa using hD₁.map_mem (L_mem_grading_zero 0)) 0
          fun j hj ↦ hD₁_L0_odd j (by
            rw [SuperVirasoro.Sector.oddIndex_ramond]; exact Int.cast_ne_zero.mpr hj)
      have hG0_even : D₁ (G K .ramond 0) ∈ grading K .ramond 0 := by
        simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hD₁.map_mem (G_mem_grading_one 0)
      have hleib := hD₁.leibniz (G_mem_grading_one 0) (G K .ramond 0)
      rw [bracket_G_G, zero_add, SuperVirasoro.Sector.twiceShift_ramond, add_zero, map_smul,
        hc₀_form, koszulSign_one_one, Units.neg_smul, one_smul,
        bracket_skew_of_mem_zero_right (grading K .ramond) _ hG0_even, neg_neg,
        ← two_smul K] at hleib
      have hod := congrArg (fun v : CenterlessSuperVirasoro K .ramond ↦ v.odd 0) hleib
      simp only [smul_odd, G_odd, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, odd_zero_bracket_G_zero_ramond _ hG0_even, mul_zero] at hod
      have hc₀ : c₀ = 0 := eq_zero_of_rat_mul (by norm_num : (2 : ℚ) ≠ 0) (by rwa [map_ofNat])
      rw [hc₀_form, hc₀, zero_smul]
  have hL_eq : ∀ m i : ℤ,
      algebraMap ℚ K ((m : ℚ) - s.oddIndex i) * (D₁ (L K s m)).odd i = 0 := fun m i ↦ by
    have hleib := hD₁.leibniz (L_mem_grading_zero 0) (L K s m)
    rw [bracket_L_L, zero_sub, zero_add, hD₁_L0, map_zero, LinearMap.zero_apply, zero_add,
      koszulSign_zero_right, one_smul, ← Int.cast_smul_eq_zsmul K, map_smul] at hleib
    have hod := congrArg (fun v : CenterlessSuperVirasoro K s ↦ v.odd i) hleib
    simp only [smul_odd, Finsupp.smul_apply, odd_bracket_L_zero, smul_eq_mul] at hod
    rw [← map_intCast (algebraMap ℚ K) (-m), Int.cast_neg] at hod
    exact rat_sub_mul_eq_zero hod
  have hG_eq : ∀ i m : ℤ,
      algebraMap ℚ K (s.oddIndex i - (m : ℚ)) * (D₁ (G K s i)).even m = 0 := fun i m ↦ by
    have hleib := hD₁.leibniz (L_mem_grading_zero 0) (G K s i)
    rw [bracket_L_G, Int.cast_zero, zero_div, zero_sub, zero_add, hD₁_L0, map_zero,
      LinearMap.zero_apply, zero_add, koszulSign_zero_right, one_smul, map_smul] at hleib
    have hev := congrArg (fun v : CenterlessSuperVirasoro K s ↦ v.even m) hleib
    simp only [smul_even, Finsupp.smul_apply, even_bracket_L_zero, smul_eq_mul] at hev
    exact rat_sub_mul_eq_zero hev
  cases s with
  | neveuSchwarz =>
    have hD₁_zero : D₁ = 0 := linearMap_ext
      (fun m ↦ CenterlessSuperVirasoro.ext
        (mem_grading_one_iff.mp (by simpa using hD₁.map_mem (L_mem_grading_zero m)))
        (Finsupp.ext fun i ↦ eq_zero_of_rat_mul
          (sub_ne_zero.mpr (neveuSchwarz_oddIndex_ne_int i m).symm) (hL_eq m i)))
      fun i ↦ CenterlessSuperVirasoro.ext
        (Finsupp.ext fun m ↦ eq_zero_of_rat_mul
          (sub_ne_zero.mpr (neveuSchwarz_oddIndex_ne_int i m)) (hG_eq i m))
        (mem_grading_zero_iff.mp (by
          simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hD₁.map_mem (G_mem_grading_one i)))
    exact ⟨x₁, hx₁, (sub_eq_zero.mp hD₁_zero).symm⟩
  | ramond =>
    let c (m : ℤ) : K := (D₁ (L K .ramond m)).odd m
    have hD₁_Lm : ∀ m : ℤ, D₁ (L K .ramond m) = c m • G K .ramond m := fun m ↦
      odd_eq_smul_G_of_mem_one (by simpa using hD₁.map_mem (L_mem_grading_zero m)) m
        fun i him ↦ eq_zero_of_rat_mul (by
          rw [SuperVirasoro.Sector.oddIndex_ramond]
          exact_mod_cast sub_ne_zero.mpr him.symm) (hL_eq m i)
    have hc_0 : c 0 = 0 := by simp [c, hD₁_L0]
    have hc_rel : ∀ m n : ℤ, algebraMap ℚ K (2 * ((m - n : ℤ) : ℚ)) * c (m + n) =
        ((2 : K) * m - n) * c m + ((m : K) - 2 * n) * c n := fun m n ↦ by
      have hleib := hD₁.leibniz (L_mem_grading_zero m) (L K .ramond n)
      rw [bracket_L_L, ← Int.cast_smul_eq_zsmul K, map_smul, hD₁_Lm, hD₁_Lm, hD₁_Lm,
        koszulSign_zero_right, one_smul, map_smul (bracket (grading K .ramond)),
        LinearMap.smul_apply, map_smul, bracket_G_L, bracket_L_G,
        SuperVirasoro.Sector.oddIndex_ramond, SuperVirasoro.Sector.oddIndex_ramond,
        show n + m = m + n by omega] at hleib
      have hod := congrArg (fun v : CenterlessSuperVirasoro K .ramond ↦
        algebraMap ℚ K 2 * v.odd (m + n)) hleib
      simp only [smul_odd, add_odd, G_odd, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_add] at hod
      have hq (a b : ℤ) : algebraMap ℚ K 2 * algebraMap ℚ K ((a : ℚ) / 2 - b) =
          (a : K) - 2 * b := by
        rw [← map_mul, show (2 : ℚ) * ((a : ℚ) / 2 - b) = a - 2 * b by ring]
        simp [map_sub, map_ofNat]
      rw [map_mul, map_intCast, mul_assoc, hod, mul_neg, mul_neg,
        mul_left_comm (algebraMap ℚ K 2) (c m), hq n m,
        mul_left_comm (algebraMap ℚ K 2) (c n), hq m n]; ring
    have hc_neg : ∀ m : ℤ, c (-m) = -c m := fun m ↦ by
      by_cases hm : m = 0
      · subst hm; simp [hc_0]
      · have h := hc_rel m (-m)
        rw [add_neg_cancel, hc_0, mul_zero] at h
        refine eq_neg_of_add_eq_zero_right (eq_zero_of_rat_mul (q := (3 : ℚ) * m)
          (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm)) ?_)
        rw [map_mul, map_ofNat, map_intCast, show ((3 : K) * m) * (c m + c (-m)) =
            ((2 : K) * m - (-m : ℤ)) * c m + ((m : K) - 2 * (-m : ℤ)) * c (-m) by
          push_cast; ring, ← h]
    have hc_2 : c 2 = (2 : K) * c 1 := by
      have h := hc_rel 1 (-2)
      rw [show (1 : ℤ) + (-2) = -1 by omega, hc_neg 1, hc_neg 2,
        show (2 : ℚ) * ((1 - (-2 : ℤ) : ℤ) : ℚ) = 6 by norm_num, map_ofNat] at h
      refine sub_eq_zero.mp (eq_zero_of_rat_mul (by norm_num : (5 : ℚ) ≠ 0) ?_)
      rw [map_ofNat, show (5 : K) * (c 2 - 2 * c 1) = (6 : K) * -c 1 -
          (((2 : K) * (1 : ℤ) - ((-2 : ℤ) : K)) * c 1 +
            (((1 : ℤ) : K) - 2 * ((-2 : ℤ) : K)) * -c 2) by push_cast; ring, h, sub_self]
    have hc_nat : ∀ n : ℕ, c (n : ℤ) = (n : K) * c 1 := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases n with _ | _ | _ | n
        · simpa using hc_0
        · simp
        · simpa using hc_2
        · have hne : (2 : ℚ) * ((1 - ((n + 2 : ℕ) : ℤ) : ℤ) : ℚ) ≠ 0 :=
            mul_ne_zero (by norm_num) (by exact_mod_cast (by omega : (1 : ℤ) - (n + 2 : ℕ) ≠ 0))
          have hstep := hc_rel 1 ((n + 2 : ℕ) : ℤ)
          rw [show (1 : ℤ) + ((n + 2 : ℕ) : ℤ) = ((n + 3 : ℕ) : ℤ) by omega,
            ih (n + 2) (by omega)] at hstep
          rw [show (n + 1 + 1 + 1 : ℕ) = n + 3 by omega]
          refine sub_eq_zero.mp (eq_zero_of_rat_mul hne ?_)
          rw [map_mul, map_ofNat, map_intCast, Int.cast_sub, Int.cast_one,
            Int.cast_natCast] at hstep ⊢
          let k : K := ((n + 2 : ℕ) : K)
          rw [show ((n + 3 : ℕ) : K) = k + 1 by
              dsimp [k]; rw [show n + 3 = (n + 2) + 1 by omega, Nat.cast_add, Nat.cast_one],
            show 2 * (1 - k) * (c ((n + 3 : ℕ) : ℤ) - (k + 1) * c 1) =
              2 * (1 - k) * c ((n + 3 : ℕ) : ℤ) -
                ((2 * 1 - k) * c 1 + (1 - 2 * k) * (k * c 1)) by ring, hstep, sub_self]
    have hc_all : ∀ m : ℤ, c m = (m : K) * c 1 := fun m ↦ by
      rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
      · simpa using hc_nat n
      · rw [hc_neg, hc_nat]; push_cast; ring
    let x₂ : CenterlessSuperVirasoro K .ramond := (-(2 : K) * c 1) • G K .ramond 0
    have hx₂ : x₂ ∈ grading K .ramond 1 := Submodule.smul_mem _ _ (G_mem_grading_one 0)
    let D₂ : CenterlessSuperVirasoro K .ramond →ₗ[K] CenterlessSuperVirasoro K .ramond :=
      D₁ - innerSuperderivation (grading K .ramond) x₂
    have hD₂ : IsLieSuperderivation (grading K .ramond) 1 D₂ :=
      hD₁.sub (isLieSuperderivation_inner (grading K .ramond) hx₂)
    have hD₂_L : ∀ m : ℤ, D₂ (L K .ramond m) = 0 := fun m ↦ by
      dsimp only [D₂]
      rw [LinearMap.sub_apply, innerSuperderivation_apply, map_smul, LinearMap.smul_apply,
        bracket_G_L, SuperVirasoro.Sector.oddIndex_ramond, Int.cast_zero, sub_zero, add_zero,
        hD₁_Lm, hc_all, smul_smul, neg_mul (2 : K) (c 1), neg_mul_neg,
        mul_comm (2 : K) (c 1), mul_assoc, ← map_ofNat (algebraMap ℚ K) 2, ← map_mul,
        show (2 : ℚ) * ((m : ℚ) / 2) = (m : ℚ) by ring, map_intCast, mul_comm (c 1), sub_self]
    have hD₂_G1_form : D₂ (G K .ramond 1) = (D₂ (G K .ramond 1)).even 1 • L K .ramond 1 := by
      have hG1_mem : D₂ (G K .ramond 1) ∈ grading K .ramond 0 := by
        simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hD₂.map_mem (G_mem_grading_one 1)
      refine even_eq_smul_L_of_mem_zero hG1_mem 1 fun m hm ↦ ?_
      have hleib := hD₂.leibniz (L_mem_grading_zero 0) (G K .ramond 1)
      rw [hD₂_L, map_zero, LinearMap.zero_apply, zero_add, bracket_L_G,
        SuperVirasoro.Sector.oddIndex_ramond, Int.cast_zero, zero_div, zero_sub, zero_add,
        Int.cast_one, koszulSign_zero_right, one_smul, map_smul] at hleib
      have hev := congrArg (fun v : CenterlessSuperVirasoro K .ramond ↦ v.even m) hleib
      simp only [smul_even, Finsupp.smul_apply, even_bracket_L_zero, smul_eq_mul] at hev
      exact eq_zero_of_rat_mul (show (1 - m : ℚ) ≠ 0 by exact_mod_cast sub_ne_zero.mpr hm.symm)
        (rat_sub_mul_eq_zero hev)
    have hD₂_G1 : D₂ (G K .ramond 1) = 0 := by
      have hleib := hD₂.leibniz (G_mem_grading_one 1) (G K .ramond 1)
      have hG1_even : D₂ (G K .ramond 1) ∈ grading K .ramond 0 := by
        simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hD₂.map_mem (G_mem_grading_one 1)
      rw [bracket_G_G, SuperVirasoro.Sector.twiceShift_ramond, add_zero, map_smul, hD₂_L,
        smul_zero, koszulSign_one_one, Units.neg_smul, one_smul,
        bracket_skew_of_mem_zero_right (grading K .ramond) _ hG1_even, neg_neg,
        ← two_smul K] at hleib
      rw [hD₂_G1_form, map_smul, LinearMap.smul_apply, bracket_L_G,
        SuperVirasoro.Sector.oddIndex_ramond, Int.cast_one, show (1 : ℤ) + 1 = 2 by omega,
        show (1 : ℚ) / 2 - 1 = -(1 / 2) by norm_num, map_neg, neg_smul, smul_neg, two_smul]
        at hleib
      have hod := congrArg (fun v : CenterlessSuperVirasoro K .ramond ↦ v.odd 2) hleib
      simp only [zero_odd, add_odd, neg_odd, smul_odd, G_odd, Finsupp.zero_apply,
        Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hod
      have hd1 : -(D₂ (G K .ramond 1)).even 1 = 0 := by
        rw [← mul_one ((D₂ (G K .ramond 1)).even 1), ← map_one (algebraMap ℚ K),
          show (1 : ℚ) = 1 / 2 + 1 / 2 by norm_num, map_add]
        calc _ = -((D₂ (G K .ramond 1)).even 1 * algebraMap ℚ K (1 / 2 : ℚ)) +
                -((D₂ (G K .ramond 1)).even 1 * algebraMap ℚ K (1 / 2 : ℚ)) := by ring
          _ = 0 := hod.symm
      rw [hD₂_G1_form, neg_eq_zero.mp hd1, zero_smul]
    have hD₂_G_ne3 (k : ℤ) (hk : k ≠ 3) : D₂ (G K .ramond k) = 0 := by
      have hleib := hD₂.leibniz (L_mem_grading_zero (k - 1)) (G K .ramond 1)
      rw [hD₂_L, map_zero, LinearMap.zero_apply, zero_add, hD₂_G1, map_zero, smul_zero,
        bracket_L_G, SuperVirasoro.Sector.oddIndex_ramond, Int.cast_one, map_smul,
        show k - 1 + 1 = k by omega] at hleib
      have hq : ((k - 1 : ℤ) : ℚ) / 2 - 1 ≠ 0 := fun h ↦ hk (by
        have : (k : ℚ) = 3 := by push_cast at h; linarith
        exact_mod_cast this)
      have hinv := congrArg (algebraMap ℚ K (((k - 1 : ℤ) : ℚ) / 2 - 1)⁻¹ • ·) hleib
      rwa [inv_rat_smul_rat_smul hq, smul_zero] at hinv
    have hD₂_G3 : D₂ (G K .ramond 3) = 0 := by
      have hleib := hD₂.leibniz (L_mem_grading_zero 1) (G K .ramond 2)
      rw [hD₂_L, map_zero, LinearMap.zero_apply, zero_add, hD₂_G_ne3 2 (by omega), map_zero,
        smul_zero, bracket_L_G, SuperVirasoro.Sector.oddIndex_ramond, Int.cast_one,
        Int.cast_ofNat, map_smul, show (1 : ℤ) + 2 = 3 by omega,
        show (1 : ℚ) / 2 - 2 = -(3 / 2) by norm_num] at hleib
      have hinv := congrArg (algebraMap ℚ K (-(3 / 2 : ℚ))⁻¹ • ·) hleib
      rwa [inv_rat_smul_rat_smul (by norm_num : -(3 / 2 : ℚ) ≠ 0), smul_zero] at hinv
    have hD₂_zero : D₂ = 0 := linearMap_ext hD₂_L fun k ↦
      if hk : k = 3 then hk ▸ hD₂_G3 else hD₂_G_ne3 k hk
    refine ⟨x₁ + x₂, add_mem hx₁ hx₂, (sub_eq_zero.mp ?_).symm⟩
    rw [innerSuperderivation_def, map_add, ← innerSuperderivation_def,
      ← innerSuperderivation_def, ← sub_sub]; exact hD₂_zero

end Derivations

/-- Every total Lie superderivation of `CenterlessSuperVirasoro K s` is inner:
`totalLieSuperderivationSubmodule = innerSuperderivationSubmodule`. -/
theorem totalLieSuperderivationSubmodule_eq_inner (K : Type*) [CommRing K] [Algebra ℚ K]
    (s : SuperVirasoro.Sector) :
    totalLieSuperderivationSubmodule (grading K s) =
      innerSuperderivationSubmodule (grading K s) := by
  refine le_antisymm (fun D hD ↦ ?_) (innerSuperderivationSubmodule_le_total (grading K s))
  obtain ⟨D₀, D₁, h₀, h₁, rfl⟩ := (mem_totalLieSuperderivationSubmodule_iff (grading K s)).mp hD
  obtain ⟨x₀, _, rfl⟩ := exists_innerSuperderivation_eq_even h₀
  obtain ⟨x₁, _, rfl⟩ := exists_innerSuperderivation_eq_odd h₁
  refine (mem_innerSuperderivationSubmodule_iff (grading K s)).mpr ⟨x₀ + x₁, ?_⟩
  rw [innerSuperderivation_def, map_add, ← innerSuperderivation_def, ← innerSuperderivation_def]

/-- Existential form: every element of `totalLieSuperderivationSubmodule` on
`CenterlessSuperVirasoro K s` is `innerSuperderivation` for some `x`. -/
theorem exists_innerSuperderivation_eq_of_mem_total {K : Type*} [CommRing K] [Algebra ℚ K]
    {s : SuperVirasoro.Sector} {D : CenterlessSuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s}
    (hD : D ∈ totalLieSuperderivationSubmodule (grading K s)) :
    ∃ x : CenterlessSuperVirasoro K s, innerSuperderivation (grading K s) x = D := by
  rw [totalLieSuperderivationSubmodule_eq_inner K s, mem_innerSuperderivationSubmodule_iff] at hD
  exact hD

end CenterlessSuperVirasoro

/-! ### 3. Derivations of `SuperVirasoro K s` and Its Central Quotient -/

namespace SuperVirasoro

open PaperLib.LieSuperalgebra.SuperVirasoro

private noncomputable def sectionLift (K : Type*) [CommRing K] (s : Sector) :
    CenterlessSuperVirasoro K s →ₗ[K] SuperVirasoro K s where
  toFun y := ⟨⟨-y.even, 0⟩, y.odd⟩
  map_add' _ _ := SuperVirasoro.ext (LieAlgebra.Virasoro.ext (by simp; abel) (by simp)) (by simp)
  map_smul' _ _ := SuperVirasoro.ext (LieAlgebra.Virasoro.ext (by simp) (by simp)) (by simp)

section SectionLift

variable {K : Type*} [CommRing K] {s : Sector}

private lemma sectionLift_mem_grading {i : ZMod 2} {y : CenterlessSuperVirasoro K s}
    (hy : y ∈ CenterlessSuperVirasoro.grading K s i) :
    sectionLift K s y ∈ SuperVirasoro.grading K s i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simpa [sectionLift] using hy
  · simp [sectionLift, LieAlgebra.Virasoro.ext_iff,
      CenterlessSuperVirasoro.mem_grading_one_iff.mp hy]

private lemma toCenterless_sectionLift (y : CenterlessSuperVirasoro K s) :
    toCenterless K s (sectionLift K s y) = y := by
  simp [sectionLift, toCenterless_apply]

end SectionLift

section Derivations

variable {K : Type*} [CommRing K] [Algebra ℚ K] {s : Sector}

private lemma sectionLift_toCenterless_sub_mem (x : SuperVirasoro K s) :
    sectionLift K s (toCenterless K s x) - x ∈ centerSubmodule (grading K s) := by
  rw [PaperLib.LieSuperalgebra.SuperVirasoro.mem_centerSubmodule_iff]
  simp [sectionLift, toCenterless_apply]

private lemma mem_centerSubmodule_eq_smul_C {z : SuperVirasoro K s}
    (hz : z ∈ centerSubmodule (grading K s)) : z = z.even.central • C K s := by
  obtain ⟨hm, ho⟩ := PaperLib.LieSuperalgebra.SuperVirasoro.mem_centerSubmodule_iff.mp hz
  exact SuperVirasoro.ext (LieAlgebra.Virasoro.ext (by simp [hm]) (by simp)) (by simp [ho])

private lemma exists_innerSuperderivation_eq_homogeneous {d : ZMod 2}
    {D : SuperVirasoro K s →ₗ[K] SuperVirasoro K s}
    (hD : IsLieSuperderivation (grading K s) d D) :
    ∃ x ∈ grading K s d, innerSuperderivation (grading K s) x = D := by
  have hDC : D (C K s) ∈ centerSubmodule (grading K s) := by
    rw [LieSuperalgebra.mem_centerSubmodule_iff]
    intro y
    have hleib := hD.leibniz (C_mem_grading_zero (K := K) (s := s)) y
    rw [bracket_C_left, map_zero, bracket_C_left, smul_zero, add_zero] at hleib
    exact hleib.symm
  have hD_center : ∀ z ∈ centerSubmodule (grading K s),
      D z ∈ centerSubmodule (grading K s) := fun z hz ↦ by
    rw [mem_centerSubmodule_eq_smul_C hz, map_smul]; exact Submodule.smul_mem _ _ hDC
  let Dbar : CenterlessSuperVirasoro K s →ₗ[K] CenterlessSuperVirasoro K s :=
    (toCenterless K s).comp (D.comp (sectionLift K s))
  have hDbar_mk (u : SuperVirasoro K s) : Dbar (toCenterless K s u) = toCenterless K s (D u) := by
    dsimp [Dbar]
    have hdiff := hD_center _ (sectionLift_toCenterless_sub_mem u)
    rwa [← ker_toCenterless K s, LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at hdiff
  have hDbar : IsLieSuperderivation (CenterlessSuperVirasoro.grading K s) d Dbar := by
    rw [isLieSuperderivation_iff]
    refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i y hy ↦ ?_, fun i y hy w ↦ ?_⟩
    · exact toCenterless_mem_grading (hD.map_mem (sectionLift_mem_grading hy))
    · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ grading K s i, toCenterless K s u = y :=
        ⟨sectionLift K s y, sectionLift_mem_grading hy, toCenterless_sectionLift y⟩
      obtain ⟨v, rfl⟩ := toCenterless_surjective K s w
      rw [← map_bracket, hDbar_mk, hD.leibniz hu v, map_add, map_units_smul, map_bracket,
        map_bracket, hDbar_mk, hDbar_mk]
  obtain ⟨y₀, hy₀, hy₀_eq⟩ : ∃ y₀ ∈ CenterlessSuperVirasoro.grading K s d,
      innerSuperderivation (CenterlessSuperVirasoro.grading K s) y₀ = Dbar := by
    rcases eq_zero_or_eq_one d with rfl | rfl
    · exact CenterlessSuperVirasoro.exists_innerSuperderivation_eq_even hDbar
    · exact CenterlessSuperVirasoro.exists_innerSuperderivation_eq_odd hDbar
  let x₀ : SuperVirasoro K s := sectionLift K s y₀
  have hx₀ : x₀ ∈ grading K s d := sectionLift_mem_grading hy₀
  let D' : SuperVirasoro K s →ₗ[K] SuperVirasoro K s :=
    D - innerSuperderivation (grading K s) x₀
  have hD' : IsLieSuperderivation (grading K s) d D' :=
    hD.sub (isLieSuperderivation_inner (grading K s) hx₀)
  have hD'_mem_center (u : SuperVirasoro K s) : D' u ∈ centerSubmodule (grading K s) := by
    rw [← ker_toCenterless K s, LinearMap.mem_ker]
    simp only [D', LinearMap.sub_apply, innerSuperderivation_apply, map_sub, map_bracket,
      x₀, toCenterless_sectionLift]
    rw [← hDbar_mk, ← hy₀_eq, innerSuperderivation_apply, sub_self]
  have hD'_bracket (u v : SuperVirasoro K s) : D' (bracket (grading K s) u v) = 0 := by
    have hhom {i : ZMod 2} {u : SuperVirasoro K s} (hu : u ∈ grading K s i)
        (v : SuperVirasoro K s) : D' (bracket (grading K s) u v) = 0 := by
      rw [hD'.leibniz hu v, mem_centerSubmodule_eq_smul_C (hD'_mem_center u), map_smul,
        LinearMap.smul_apply, bracket_C_left, smul_zero,
        mem_centerSubmodule_eq_smul_C (hD'_mem_center v), map_smul, bracket_C_right,
        smul_zero, smul_zero, add_zero]
    rw [← proj_zero_add_proj_one (grading K s) u, map_add, LinearMap.add_apply, map_add,
      hhom (proj_mem (grading K s) 0 u) v, hhom (proj_mem (grading K s) 1 u) v, add_zero]
  have hD'_ker : LinearMap.ker D' = ⊤ := by
    rw [eq_top_iff, ← derivedSubmodule_eq_top K s, derivedSubmodule_le_iff]; exact hD'_bracket
  exact ⟨x₀, hx₀, (sub_eq_zero.mp (LinearMap.ext fun u ↦ by
    rw [LinearMap.zero_apply, ← LinearMap.mem_ker, hD'_ker]; trivial)).symm⟩

/-- Every even Lie superderivation of `SuperVirasoro K s` is inner, realized by an even
element. -/
theorem exists_innerSuperderivation_eq_even
    {D : SuperVirasoro K s →ₗ[K] SuperVirasoro K s}
    (hD : IsLieSuperderivation (grading K s) 0 D) :
    ∃ x ∈ grading K s 0, innerSuperderivation (grading K s) x = D :=
  exists_innerSuperderivation_eq_homogeneous hD

/-- Every odd Lie superderivation of `SuperVirasoro K s` is inner, realized by an odd element. -/
theorem exists_innerSuperderivation_eq_odd
    {D : SuperVirasoro K s →ₗ[K] SuperVirasoro K s}
    (hD : IsLieSuperderivation (grading K s) 1 D) :
    ∃ x ∈ grading K s 1, innerSuperderivation (grading K s) x = D :=
  exists_innerSuperderivation_eq_homogeneous hD

end Derivations

/-- Every total Lie superderivation of `SuperVirasoro K s` is inner:
`totalLieSuperderivationSubmodule = innerSuperderivationSubmodule`. -/
theorem totalLieSuperderivationSubmodule_eq_inner (K : Type*) [CommRing K] [Algebra ℚ K]
    (s : Sector) :
    totalLieSuperderivationSubmodule (grading K s) =
      innerSuperderivationSubmodule (grading K s) := by
  refine le_antisymm (fun D hD ↦ ?_) (innerSuperderivationSubmodule_le_total (grading K s))
  obtain ⟨D₀, D₁, h₀, h₁, rfl⟩ := (mem_totalLieSuperderivationSubmodule_iff (grading K s)).mp hD
  obtain ⟨x₀, _, rfl⟩ := exists_innerSuperderivation_eq_even h₀
  obtain ⟨x₁, _, rfl⟩ := exists_innerSuperderivation_eq_odd h₁
  refine (mem_innerSuperderivationSubmodule_iff (grading K s)).mpr ⟨x₀ + x₁, ?_⟩
  rw [innerSuperderivation_def, map_add, ← innerSuperderivation_def, ← innerSuperderivation_def]

/-- Existential form: every element of `totalLieSuperderivationSubmodule` on `SuperVirasoro K s`
is `innerSuperderivation` for some `x`. -/
theorem exists_innerSuperderivation_eq_of_mem_total {K : Type*} [CommRing K] [Algebra ℚ K]
    {s : Sector} {D : SuperVirasoro K s →ₗ[K] SuperVirasoro K s}
    (hD : D ∈ totalLieSuperderivationSubmodule (grading K s)) :
    ∃ x : SuperVirasoro K s, innerSuperderivation (grading K s) x = D := by
  rw [totalLieSuperderivationSubmodule_eq_inner K s, mem_innerSuperderivationSubmodule_iff] at hD
  exact hD

/-- Every total Lie superderivation of the central quotient
`SuperVirasoro K s ⧸ centerSubmodule (grading K s)` is inner. -/
theorem quotient_totalLieSuperderivationSubmodule_eq_inner (K : Type*) [CommRing K] [Algebra ℚ K]
    (s : Sector) :
    let _ := decompositionQuotientGrading (grading K s)
      (isGradedIdeal_centerSubmodule (grading K s)).isGradedSubmodule
    let _ := quotientLieSuperalgebra (grading K s)
      (isGradedIdeal_centerSubmodule (grading K s))
    totalLieSuperderivationSubmodule (quotientGrading (grading K s)
        (centerSubmodule (grading K s))) =
      innerSuperderivationSubmodule (quotientGrading (grading K s)
        (centerSubmodule (grading K s))) := by
  let _ := decompositionQuotientGrading (grading K s)
    (isGradedIdeal_centerSubmodule (grading K s)).isGradedSubmodule
  let _ := quotientLieSuperalgebra (grading K s)
    (isGradedIdeal_centerSubmodule (grading K s))
  exact totalLieSuperderivationSubmodule_eq_inner_of_superEquiv (quotientCenterEquiv K s)
    (CenterlessSuperVirasoro.totalLieSuperderivationSubmodule_eq_inner K s)

/-! ### 4. Non-Vacuity and Sharpness Witnesses over `ℚ` -/

section Witnesses

/-- Over `ℚ`, the inner superderivation `ad(L_1)` on the Ramond super Virasoro algebra is
nonzero. -/
theorem innerSuperderivation_L_one_ramond_ne_zero :
    innerSuperderivation (grading ℚ .ramond) (L ℚ .ramond 1) ≠ 0 := by
  intro h
  have heval := congrArg (fun v : SuperVirasoro ℚ .ramond ↦ evenCoeff v 1)
    (LinearMap.congr_fun h (L ℚ .ramond 0))
  rw [innerSuperderivation_apply, bracket_L_L, sub_zero, add_zero, one_zsmul] at heval
  simp at heval

/-- Over `ℚ`, the identity endomorphism `LinearMap.id` on `SuperVirasoro ℚ s` is not a Lie
superderivation of any parity `d : ZMod 2`. -/
theorem not_isLieSuperderivation_id (s : Sector) (d : ZMod 2) :
    ¬ IsLieSuperderivation (grading ℚ s) d LinearMap.id := by
  intro hD
  have hleib := hD.leibniz (L_mem_grading_zero (K := ℚ) (s := s) 1) (L ℚ s 0)
  simp only [LinearMap.id_apply, one_smul, bracket_L_L, sub_zero, add_zero] at hleib
  have hev := congrArg (fun v : SuperVirasoro ℚ s ↦ evenCoeff v 1) hleib
  simp only [evenCoeff_add, evenCoeff_L, ↓reduceIte] at hev
  norm_num at hev

end Witnesses

end SuperVirasoro

end LieSuperalgebra
