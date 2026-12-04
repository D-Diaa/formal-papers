module

public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Binary Reed–Muller Minimum Distance and Reed's Affine-Flat Majority Decoding

This module develops Reed's affine coordinate-flat parity-sum principle over $\mathbb{F}_2$, the
exact minimum Hamming distance $d_{\min}(\mathcal{R}_2(r, m)) = 2^{m - r}$ for $0 \le r \le m$,
and Reed's recursive majority-logic bounded-distance decoder (`Coding.reedMajorityBit`,
`Coding.reedMajorityPeel`, and `Coding.reedMajorityDecode`) correcting up to
$\lfloor (2^{m - r} - 1) / 2 \rfloor$ errors, together with concrete witnesses for the
$[8, 4, 4]_2$ code $\mathcal{R}_2(1, 3)$.

## Main declarations

* `Coding.reedMullerFlat`, `Coding.reedMullerFlat_def`, `Coding.mem_reedMullerFlat_iff`,
  `Coding.card_reedMullerFlat`, `Coding.pairwiseDisjoint_reedMullerFlat`,
  `Coding.biUnion_reedMullerFlat`.
* `Coding.indicatorExponent`, `Coding.indicatorExponent_def`, `Coding.indicatorExponent_apply`,
  `Coding.sum_indicatorExponent`, `Coding.indicatorExponent_mem_reducedExponentsLE`,
  `Coding.indicatorExponent_mem_zmod_two`.
* `Coding.sum_reedMullerFlat_monomialFun_zmod_two`, `Coding.sum_reedMullerFlat_eq_repr`.
* `Coding.le_hammingNorm_of_mem_reedMullerCode_zmod_two`,
  `Coding.hammingNorm_monomialFun_indicatorExponent`,
  `Coding.hammingMinDist_reedMullerCode_zmod_two`.
* `Coding.reedMajorityBit`, `Coding.reedMajorityBit_def`, `Coding.reedMajorityBit_eq_repr`,
  `Coding.reedMajorityPeel`, `Coding.reedMajorityPeel_zero`, `Coding.reedMajorityPeel_succ`,
  `Coding.reedMajorityPeel_mem_reedMullerCode`, `Coding.reedMajorityPeel_eq_of_dist_lt`,
  `Coding.reedMajorityDecode`, `Coding.reedMajorityDecode_def`,
  `Coding.reedMajorityDecode_mem`, `Coding.hammingDist_lt_of_reedMajorityDecode_eq_some`,
  `Coding.reedMajorityDecode_eq_some_of_dist_lt`,
  `Coding.reedMajorityDecode_eq_none_of_forall_dist_ge`.
* `Coding.hammingMinDist_reedMullerCode_zmod_two_one_three`,
  `Coding.reedMajorityDecode_zmod_two_one_three_some`,
  `Coding.reedMajorityDecode_zmod_two_one_three_none`.
-/

@[expose] public section

open Finset Submodule TauCeti
open scoped BigOperators

namespace Coding

/-! ### 1. Coordinate flats, indicator exponents, and Reed's parity-sum identity -/

section CoordinateFlats

/-- The affine coordinate flat in $\mathbb{F}_2^m$ of vectors matching `u` on all coordinates
outside `S`. -/
def reedMullerFlat {m : ℕ} (S : Finset (Fin m))
    (u : {j : Fin m // j ∉ S} → ZMod 2) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun x ↦ ∀ j : {j : Fin m // j ∉ S}, x j.1 = u j

/-- Definitional formula for `Coding.reedMullerFlat`. -/
theorem reedMullerFlat_def {m : ℕ} (S : Finset (Fin m))
    (u : {j : Fin m // j ∉ S} → ZMod 2) :
    reedMullerFlat S u =
      Finset.univ.filter fun x ↦ ∀ j : {j : Fin m // j ∉ S}, x j.1 = u j :=
  (rfl)

@[simp, grind =]
theorem mem_reedMullerFlat_iff {m : ℕ} {S : Finset (Fin m)}
    {u : {j : Fin m // j ∉ S} → ZMod 2} {x : Fin m → ZMod 2} :
    x ∈ reedMullerFlat S u ↔ ∀ j : {j : Fin m // j ∉ S}, x j.1 = u j := by
  simp [reedMullerFlat]

private def flatParam {m : ℕ} (S : Finset (Fin m))
    (u : {j : Fin m // j ∉ S} → ZMod 2) :
    ({j : Fin m // j ∈ S} → ZMod 2) → (Fin m → ZMod 2) :=
  fun v j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else u ⟨j, hj⟩

private lemma flatParam_mem {m : ℕ} (S : Finset (Fin m))
    (u : {j : Fin m // j ∉ S} → ZMod 2) (v : {j : Fin m // j ∈ S} → ZMod 2) :
    flatParam S u v ∈ reedMullerFlat S u := by
  rw [mem_reedMullerFlat_iff]
  intro j
  simp [flatParam, j.2]

private lemma flatParam_inj {m : ℕ} (S : Finset (Fin m))
    (u : {j : Fin m // j ∉ S} → ZMod 2) :
    Function.Injective (flatParam S u) := by
  intro v₁ v₂ h
  ext j
  have hj := congrFun h j.1
  simpa [flatParam, j.2] using hj

private lemma exists_flatParam_eq {m : ℕ} {S : Finset (Fin m)}
    {u : {j : Fin m // j ∉ S} → ZMod 2} {x : Fin m → ZMod 2}
    (hx : x ∈ reedMullerFlat S u) :
    ∃ v : {j : Fin m // j ∈ S} → ZMod 2, flatParam S u v = x := by
  refine ⟨fun j ↦ x j.1, funext fun j ↦ ?_⟩
  by_cases hj : j ∈ S
  · simp [flatParam, hj]
  · simp [flatParam, hj, mem_reedMullerFlat_iff.mp hx ⟨j, hj⟩]

private lemma sum_reedMullerFlat_eq_sum_param {m : ℕ} {β : Type*} [AddCommMonoid β]
    (S : Finset (Fin m)) (u : {j : Fin m // j ∉ S} → ZMod 2)
    (f : (Fin m → ZMod 2) → β) :
    ∑ x ∈ reedMullerFlat S u, f x =
      ∑ v : {j : Fin m // j ∈ S} → ZMod 2, f (flatParam S u v) := by
  symm
  refine Finset.sum_bij (fun v _ ↦ flatParam S u v) (fun v _ ↦ flatParam_mem S u v)
    (fun v₁ _ v₂ _ h ↦ flatParam_inj S u h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨v, hv⟩ := exists_flatParam_eq hx
  exact ⟨v, Finset.mem_univ v, hv⟩

private lemma card_compl_fun_zmod_two {m : ℕ} (S : Finset (Fin m)) :
    Fintype.card ({j : Fin m // j ∉ S} → ZMod 2) = 2 ^ (m - #S) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

/-- Each coordinate flat `reedMullerFlat S u` has cardinality $2^{|S|}$. -/
@[simp]
theorem card_reedMullerFlat {m : ℕ} (S : Finset (Fin m))
    (u : {j : Fin m // j ∉ S} → ZMod 2) :
    #(reedMullerFlat S u) = 2 ^ #S := by
  have hcard : #(reedMullerFlat S u) = Fintype.card ({j : Fin m // j ∈ S} → ZMod 2) := by
    symm
    refine Finset.card_bij (fun v _ ↦ flatParam S u v) (fun v _ ↦ flatParam_mem S u v)
      (fun v₁ _ v₂ _ h ↦ flatParam_inj S u h) fun x hx ↦ ?_
    obtain ⟨v, hv⟩ := exists_flatParam_eq hx
    exact ⟨v, Finset.mem_univ v, hv⟩
  rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- Distinct complementary assignments determine disjoint coordinate flats. -/
theorem pairwiseDisjoint_reedMullerFlat {m : ℕ} (S : Finset (Fin m))
    {u₁ u₂ : {j : Fin m // j ∉ S} → ZMod 2} (hne : u₁ ≠ u₂) :
    Disjoint (reedMullerFlat S u₁) (reedMullerFlat S u₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext j
  rw [← mem_reedMullerFlat_iff.mp hx₁ j, ← mem_reedMullerFlat_iff.mp hx₂ j]

/-- The coordinate flats `reedMullerFlat S u` cover and partition $\mathbb{F}_2^m$. -/
@[simp]
theorem biUnion_reedMullerFlat {m : ℕ} (S : Finset (Fin m)) :
    Finset.univ.biUnion (reedMullerFlat S) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_reedMullerFlat_iff, iff_true]
  exact ⟨fun j ↦ x j.1, fun _ ↦ rfl⟩

/-- The binary subset-indicator exponent tuple `j ↦ if j ∈ S then 1 else 0` attached to
`S : Finset (Fin m)`. -/
def indicatorExponent {m : ℕ} (S : Finset (Fin m)) : Fin m → ℕ :=
  fun j ↦ if j ∈ S then 1 else 0

/-- Definitional formula for `Coding.indicatorExponent`. -/
theorem indicatorExponent_def {m : ℕ} (S : Finset (Fin m)) :
    indicatorExponent S = fun j ↦ if j ∈ S then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem indicatorExponent_apply {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    indicatorExponent S j = if j ∈ S then 1 else 0 :=
  (rfl)

/-- The coordinate sum of `indicatorExponent S` is `#S`. -/
theorem sum_indicatorExponent {m : ℕ} (S : Finset (Fin m)) :
    ∑ j : Fin m, indicatorExponent S j = #S := by
  simp [indicatorExponent]

private lemma indicatorExponent_injective {m : ℕ} :
    Function.Injective (indicatorExponent (m := m)) := by
  intro S₁ S₂ h
  ext j
  have hj := congrFun h j
  simp only [indicatorExponent_apply] at hj
  by_cases h₁ : j ∈ S₁ <;> by_cases h₂ : j ∈ S₂ <;> simp [h₁, h₂] at hj ⊢

private lemma eq_indicatorExponent_of_mem_reducedExponents {m : ℕ} {i : Fin m → ℕ}
    (hi : i ∈ reducedExponents 2 m) :
    indicatorExponent (Finset.univ.filter fun j : Fin m ↦ i j = 1) = i := by
  ext j
  have hj := mem_reducedExponents_iff.mp hi j
  simp only [indicatorExponent_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1
  · exact h1.symm
  · omega

/-- When `#S ≤ r`, `indicatorExponent S` lies in `reducedExponentsLE 2 (r : ℤ) m`. -/
theorem indicatorExponent_mem_reducedExponentsLE {m r : ℕ} (S : Finset (Fin m))
    (hS : #S ≤ r) :
    indicatorExponent S ∈ reducedExponentsLE 2 (r : ℤ) m := by
  rw [mem_reducedExponentsLE_iff]
  refine ⟨fun j ↦ by simp only [indicatorExponent_apply]; split_ifs <;> omega, ?_⟩
  rw [← Nat.cast_sum, sum_indicatorExponent]
  exact Int.ofNat_le.mpr hS

/-- Specialization of `Coding.indicatorExponent_mem_reducedExponentsLE` to
`Fintype.card (ZMod 2)`. -/
theorem indicatorExponent_mem_zmod_two {m r : ℕ} (S : Finset (Fin m)) (hS : #S ≤ r) :
    indicatorExponent S ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m := by
  simpa [ZMod.card] using indicatorExponent_mem_reducedExponentsLE S hS

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma sum_zmod_two_pow (k : ℕ) :
    ∑ a : ZMod 2, a ^ k = if k = 0 then 0 else 1 := by
  rcases k with _ | k
  · decide
  · rw [ite_eq_right (Nat.succ_ne_zero k)]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp

/-- **Reed's monomial flat-sum lemma over $\mathbb{F}_2$**: for any $i \in \Omega_{2, m, \le |S|}$
and any complementary assignment $u$, summing $m_i$ over `reedMullerFlat S u` yields $1$ if
$i = \mathrm{indicatorExponent}\, S$ and $0$ otherwise. -/
theorem sum_reedMullerFlat_monomialFun_zmod_two {m : ℕ} (S : Finset (Fin m))
    (u : {j : Fin m // j ∉ S} → ZMod 2) {i : Fin m → ℕ}
    (hi : i ∈ reducedExponentsLE 2 (#S : ℤ) m) :
    ∑ x ∈ reedMullerFlat S u, monomialFun (ZMod 2) i x =
      if i = indicatorExponent S then 1 else 0 := by
  classical
  rcases mem_reducedExponentsLE_iff.mp hi with ⟨hi_lt, hi_sum⟩
  rw [← Nat.cast_sum] at hi_sum
  have hi_le : ∑ j : Fin m, i j ≤ #S := Int.ofNat_le.mp hi_sum
  rw [sum_reedMullerFlat_eq_sum_param]
  have hprod (v : {j : Fin m // j ∈ S} → ZMod 2) :
      monomialFun (ZMod 2) i (flatParam S u v) =
        (∏ j : {j : Fin m // j ∈ S}, v j ^ i j.1) *
          (∏ j : {j : Fin m // j ∉ S}, u j ^ i j.1) := by
    rw [monomialFun_apply]
    rw [← Fintype.prod_equiv (Equiv.sumCompl (· ∈ S))
      (fun k ↦ Sum.elim (fun j : {j : Fin m // j ∈ S} ↦ v j ^ i j.1)
        (fun j : {j : Fin m // j ∉ S} ↦ u j ^ i j.1) k)
      (fun j : Fin m ↦ flatParam S u v j ^ i j)
      (fun k ↦ by
        rcases k with j | j
        · simp [flatParam, j.2]
        · simp [flatParam, j.2])]
    exact Fintype.prod_sum_type _
  simp_rw [hprod]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun j : {j : Fin m // j ∈ S} ↦ fun a : ZMod 2 ↦
    a ^ i j.1)]
  by_cases h_all : ∀ j : Fin m, j ∈ S → i j = 1
  · have hsum_S : ∑ j ∈ S, i j = #S := by
      calc
        ∑ j ∈ S, i j = ∑ _j ∈ S, 1 := Finset.sum_congr rfl fun j hj ↦ h_all j hj
        _ = #S := by simp
    have hsum_compl : ∑ j ∈ Sᶜ, i j = 0 := by
      have hsplit := Finset.sum_add_sum_compl S i
      omega
    have h_out : ∀ j : Fin m, j ∉ S → i j = 0 := fun j hj ↦
      Finset.sum_eq_zero_iff.mp hsum_compl j (Finset.mem_compl.mpr hj)
    have hi_eq : i = indicatorExponent S := by
      ext j
      by_cases hj : j ∈ S
      · simp [indicatorExponent_apply, hj, h_all j hj]
      · simp [indicatorExponent_apply, hj, h_out j hj]
    rw [ite_eq_left hi_eq]
    have hp1 : (∏ j : {j : Fin m // j ∈ S}, ∑ a : ZMod 2, a ^ i j.1) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by rw [h_all j.1 j.2, sum_zmod_two_pow]; simp
    have hp2 : (∏ j : {j : Fin m // j ∉ S}, u j ^ i j.1) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by rw [h_out j.1 j.2, pow_zero]
    rw [hp1, hp2, mul_one]
  · push Not at h_all
    rcases h_all with ⟨j₀, hj₀S, hj₀_ne⟩
    have hj₀_zero : i j₀ = 0 := by have := hi_lt j₀; omega
    have hi_ne : i ≠ indicatorExponent S := fun h ↦ by
      have := congrFun h j₀
      simp [indicatorExponent_apply, hj₀S, hj₀_ne] at this
    rw [ite_eq_right hi_ne]
    have hp1 : (∏ j : {j : Fin m // j ∈ S}, ∑ a : ZMod 2, a ^ i j.1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀S⟩ : {j : Fin m // j ∈ S}))
        (by rw [hj₀_zero, sum_zmod_two_pow]; simp)
    rw [hp1, zero_mul]

/-- **Reed's basis-coefficient flat-sum theorem**: for `c : reedMullerCode (ZMod 2) (r : ℤ) m`
and any subset `S : Finset (Fin m)` of size `#S = r`, the sum of `c` over `reedMullerFlat S u`
recovers the basis coordinate of `c` at `indicatorExponent S`, independently of `u`. -/
theorem sum_reedMullerFlat_eq_repr {r m : ℕ} (c : reedMullerCode (ZMod 2) (r : ℤ) m)
    {S : Finset (Fin m)} (hS : #S = r) (u : {j : Fin m // j ∉ S} → ZMod 2) :
    ∑ x ∈ reedMullerFlat S u, (c : (Fin m → ZMod 2) → ZMod 2) x =
      (reedMullerCodeBasis (ZMod 2) (r : ℤ) m).repr c
        ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS.le⟩ := by
  classical
  let b := reedMullerCodeBasis (ZMod 2) (r : ℤ) m
  let i₀ : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m} :=
    ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS.le⟩
  have hrepr : ∀ x : Fin m → ZMod 2,
      (c : (Fin m → ZMod 2) → ZMod 2) x =
        ∑ i, b.repr c i * monomialFun (ZMod 2) i.1 x := by
    intro x
    have hx := congrFun (congrArg Subtype.val (b.sum_repr c)) x
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, coe_reedMullerCodeBasis_apply, b] at hx
    exact hx.symm
  calc
    ∑ x ∈ reedMullerFlat S u, (c : (Fin m → ZMod 2) → ZMod 2) x
      = ∑ x ∈ reedMullerFlat S u, ∑ i, b.repr c i * monomialFun (ZMod 2) i.1 x :=
        Finset.sum_congr rfl fun x _ ↦ hrepr x
    _ = ∑ i, b.repr c i * ∑ x ∈ reedMullerFlat S u, monomialFun (ZMod 2) i.1 x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i, b.repr c i * if i.1 = indicatorExponent S then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine sum_reedMullerFlat_monomialFun_zmod_two S u ?_
        simpa [ZMod.card, hS] using i.2
    _ = b.repr c i₀ := by
        rw [Fintype.sum_eq_single i₀]
        · simp [i₀]
        · intro i hne
          have hne' : i.1 ≠ indicatorExponent S := fun h ↦ hne (Subtype.ext h)
          simp [hne']

end CoordinateFlats

/-! ### 2. Exact minimum distance of binary Reed–Muller codes -/

section MinimumDistance

private lemma card_le_hammingNorm_of_forall_sum_reedMullerFlat_ne_zero {m : ℕ}
    (S : Finset (Fin m)) {c : (Fin m → ZMod 2) → ZMod 2}
    (hsum : ∀ u : {j : Fin m // j ∉ S} → ZMod 2, ∑ x ∈ reedMullerFlat S u, c x ≠ 0) :
    2 ^ (m - #S) ≤ hammingNorm c := by
  classical
  have hex : ∀ u : {j : Fin m // j ∉ S} → ZMod 2,
      ∃ x ∈ reedMullerFlat S u, c x ≠ 0 := by
    intro u
    by_contra hnone
    push Not at hnone
    exact hsum u (Finset.sum_eq_zero hnone)
  let pick : ({j : Fin m // j ∉ S} → ZMod 2) → (Fin m → ZMod 2) :=
    fun u ↦ Classical.choose (hex u)
  have hpick_mem : ∀ u, pick u ∈ reedMullerFlat S u :=
    fun u ↦ (Classical.choose_spec (hex u)).1
  have hpick_ne : ∀ u, c (pick u) ≠ 0 :=
    fun u ↦ (Classical.choose_spec (hex u)).2
  have hpick_inj : Function.Injective pick := by
    intro u₁ u₂ h
    by_contra hne
    have hdisj := pairwiseDisjoint_reedMullerFlat S hne
    exact Finset.disjoint_left.mp hdisj (hpick_mem u₁) (h ▸ hpick_mem u₂)
  have hle : Fintype.card ({j : Fin m // j ∉ S} → ZMod 2) ≤
      #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦ c x ≠ 0) :=
    Finset.card_le_card_of_injOn pick
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_ne u⟩)
      (fun u₁ _ u₂ _ h ↦ hpick_inj h)
  rw [card_compl_fun_zmod_two] at hle
  simpa [hammingNorm] using hle

private lemma mem_reedMullerCode_pred_of_repr_top_eq_zero {r m : ℕ}
    (c : reedMullerCode (ZMod 2) ((r + 1 : ℕ) : ℤ) m)
    (htop : ∀ S : Finset (Fin m), ∀ hS : #S = r + 1,
      (reedMullerCodeBasis (ZMod 2) ((r + 1 : ℕ) : ℤ) m).repr c
        ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS.le⟩ = 0) :
    (c : (Fin m → ZMod 2) → ZMod 2) ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  classical
  let b := reedMullerCodeBasis (ZMod 2) ((r + 1 : ℕ) : ℤ) m
  have hsum := congrArg Subtype.val (b.sum_repr c)
  rw [← hsum, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, coe_reedMullerCodeBasis_apply]
  rcases mem_reducedExponentsLE_iff.mp i.2 with ⟨hi_lt, hi_sum⟩
  have hi_lt2 : ∀ j : Fin m, i.1 j < 2 := fun j ↦ (hi_lt j).trans_eq (ZMod.card 2)
  rw [← Nat.cast_sum] at hi_sum
  have hi_le : ∑ j : Fin m, i.1 j ≤ r + 1 := Int.ofNat_le.mp hi_sum
  by_cases hlt : ∑ j : Fin m, i.1 j ≤ r
  · refine Submodule.smul_mem _ _ (monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_)
    · rw [mem_reducedExponents_iff]; exact hi_lt
    · rw [← Nat.cast_sum]; exact Int.ofNat_le.mpr hlt
  · have heq : ∑ j : Fin m, i.1 j = r + 1 := by omega
    let S := Finset.univ.filter fun j : Fin m ↦ i.1 j = 1
    have hS_ind : indicatorExponent S = i.1 :=
      eq_indicatorExponent_of_mem_reducedExponents (mem_reducedExponents_iff.mpr hi_lt2)
    have hS_card : #S = r + 1 := by
      rw [← sum_indicatorExponent S, hS_ind, heq]
    have hi_eq : i = ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS_card.le⟩ :=
      Subtype.ext hS_ind.symm
    have hzero : b.repr c i = 0 := by rw [hi_eq]; exact htop S hS_card
    rw [hzero, zero_smul]
    exact Submodule.zero_mem _

/-- **Binary Reed–Muller minimum-weight lower bound**: for $r \le m$, every nonzero codeword of
$\mathcal{R}_2(r, m)$ has Hamming weight at least $2^{m - r}$. -/
theorem le_hammingNorm_of_mem_reedMullerCode_zmod_two {r m : ℕ} (hrm : r ≤ m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m)
    (hc0 : c ≠ 0) :
    2 ^ (m - r) ≤ hammingNorm c := by
  induction r generalizing c with
  | zero =>
    let b := reedMullerCodeBasis (ZMod 2) (0 : ℤ) m
    have hrepr0 : b.repr ⟨c, hc⟩
        ⟨indicatorExponent ∅, indicatorExponent_mem_zmod_two ∅ (by simp)⟩ ≠ 0 := by
      intro hzero
      apply hc0
      have hsum : ↑(∑ i, b.repr ⟨c, hc⟩ i • b i) = c :=
        congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
      rw [← hsum]
      have hall : ∀ i : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (0 : ℤ) m},
          b.repr ⟨c, hc⟩ i = 0 := by
        intro i
        rcases mem_reducedExponentsLE_iff.mp i.2 with ⟨_, hisum⟩
        rw [← Nat.cast_sum] at hisum
        have hi0 : ∑ j : Fin m, i.1 j = 0 := by
          have : ∑ j : Fin m, i.1 j ≤ 0 := Int.ofNat_le.mp hisum
          omega
        have hi_eq : i = ⟨indicatorExponent ∅, indicatorExponent_mem_zmod_two ∅ (by simp)⟩ := by
          ext j
          have hj0 := Finset.sum_eq_zero_iff.mp hi0 j (Finset.mem_univ j)
          simp [indicatorExponent_apply, hj0]
        rwa [hi_eq]
      simp [hall]
    have hsum := card_le_hammingNorm_of_forall_sum_reedMullerFlat_ne_zero ∅ fun u ↦ by
      rw [sum_reedMullerFlat_eq_repr ⟨c, hc⟩ (Finset.card_empty : #(∅ : Finset (Fin m)) = 0) u]
      exact hrepr0
    simpa using hsum
  | succ r ih =>
    by_cases htop : ∀ S : Finset (Fin m), ∀ hS : #S = r + 1,
        (reedMullerCodeBasis (ZMod 2) ((r + 1 : ℕ) : ℤ) m).repr ⟨c, hc⟩
          ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS.le⟩ = 0
    · have hc_pred : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m :=
        mem_reedMullerCode_pred_of_repr_top_eq_zero ⟨c, hc⟩ htop
      have hih := ih (Nat.le_of_succ_le hrm) hc_pred hc0
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hih
    · push Not at htop
      rcases htop with ⟨S, hS, hrepr_ne⟩
      have hle := card_le_hammingNorm_of_forall_sum_reedMullerFlat_ne_zero S fun u ↦ by
        rw [sum_reedMullerFlat_eq_repr ⟨c, hc⟩ hS u]
        exact hrepr_ne
      simpa [hS] using hle

/-- Over $\mathbb{F}_2$, the indicator monomial function
`monomialFun (ZMod 2) (indicatorExponent S)` has Hamming weight $2^{m - |S|}$. -/
theorem hammingNorm_monomialFun_indicatorExponent {m : ℕ} (S : Finset (Fin m)) :
    hammingNorm (monomialFun (ZMod 2) (indicatorExponent S)) = 2 ^ (m - #S) := by
  classical
  have hfilt :
      (Finset.univ.filter fun x : Fin m → ZMod 2 ↦
        monomialFun (ZMod 2) (indicatorExponent S) x ≠ 0) =
        reedMullerFlat Sᶜ (fun _ ↦ 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reedMullerFlat_iff,
      monomialFun_apply, Finset.prod_ne_zero_iff]
    constructor
    · intro hx j
      have hjS : j.1 ∈ S := by simpa using j.2
      have hne : x j.1 ^ indicatorExponent S j.1 ≠ 0 := hx j.1 trivial
      have h1 : x j.1 ≠ 0 := by simpa [indicatorExponent_apply, hjS] using hne
      exact (zmod_two_eq_zero_or_one (x j.1)).resolve_left h1
    · intro hx j _
      by_cases hj : j ∈ S
      · have hjc : j ∉ Sᶜ := Finset.notMem_compl.mpr hj
        rw [indicatorExponent_apply, ite_eq_left hj, pow_one, hx ⟨j, hjc⟩]
        decide
      · rw [indicatorExponent_apply, ite_eq_right hj, pow_zero]
        decide
  rw [hammingNorm, hfilt, card_reedMullerFlat, Finset.card_compl, Fintype.card_fin]

/-- **Exact minimum distance of binary Reed–Muller codes**: for $0 \le r \le m$,
`reedMullerCode (ZMod 2) (r : ℤ) m` has minimum Hamming distance $2^{m - r}$. -/
@[simp]
theorem hammingMinDist_reedMullerCode_zmod_two (r m : ℕ) (hrm : r ≤ m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist =
      2 ^ (m - r) := by
  let S₀ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < r
  have hS₀_card : #S₀ = r := by
    rw [← Finset.card_range r]
    refine Finset.card_bij (fun (j : Fin m) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    have hk_lt : k < r := Finset.mem_range.mp hk
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
  let w : (Fin m → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) (indicatorExponent S₀)
  have hw_mem : w ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
    refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
    · rw [mem_reducedExponents_iff, ZMod.card]
      intro j; simp [indicatorExponent_apply]; split_ifs <;> omega
    · rw [← Nat.cast_sum, sum_indicatorExponent, hS₀_card]
  have hw_norm : hammingNorm w = 2 ^ (m - r) := by
    simpa [w, hS₀_card] using hammingNorm_monomialFun_indicatorExponent S₀
  have hw0 : w ≠ 0 := fun h ↦ by
    have hpow : 0 < 2 ^ (m - r) := Nat.pow_pos (by decide)
    rw [h, hammingNorm_zero] at hw_norm
    omega
  have hC : (reedMullerCode (ZMod 2) (r : ℤ) m).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hw0 (AddSubgroup.mem_bot.mp (hbot ▸ hw_mem))
  refine le_antisymm ?_ ?_
  · rw [← hw_norm]
    exact Set.hammingMinDist_le_hammingNorm (reedMullerCode (ZMod 2) (r : ℤ) m).zero_mem
      hw_mem hw0
  · exact (Set.le_hammingMinDist_iff_hammingNorm hC).mpr fun c hc hc0 ↦
      le_hammingNorm_of_mem_reedMullerCode_zmod_two hrm hc hc0

end MinimumDistance

/-! ### 3. Reed's majority-logic decoder -/

section MajorityDecoding

/-- Reed's majority vote on the coordinate flats parallel to `S`: returns `1` when strictly more
than half of the $2^{m - |S|}$ flats `reedMullerFlat S u` have sum `1` on `w`, and `0`
otherwise. -/
def reedMajorityBit {m : ℕ} (S : Finset (Fin m)) (w : (Fin m → ZMod 2) → ZMod 2) : ZMod 2 :=
  if 2 ^ (m - #S) <
      2 * #(Finset.univ.filter fun u : {j : Fin m // j ∉ S} → ZMod 2 ↦
        ∑ x ∈ reedMullerFlat S u, w x = 1) then
    1
  else 0

/-- Definitional formula for `Coding.reedMajorityBit`. -/
theorem reedMajorityBit_def {m : ℕ} (S : Finset (Fin m)) (w : (Fin m → ZMod 2) → ZMod 2) :
    reedMajorityBit S w =
      if 2 ^ (m - #S) <
          2 * #(Finset.univ.filter fun u : {j : Fin m // j ∉ S} → ZMod 2 ↦
            ∑ x ∈ reedMullerFlat S u, w x = 1) then
        1
      else 0 :=
  (rfl)

/-- **Reed's majority-bit recovery theorem**: if `c ∈ reedMullerCode (ZMod 2) (s : ℤ) m` satisfies
`2 * hammingDist w c.1 < 2 ^ (m - s)` and `#S = s`, then `reedMajorityBit S w` recovers the exact
basis coefficient of `c` at `indicatorExponent S`. -/
theorem reedMajorityBit_eq_repr {s m : ℕ} {w : (Fin m → ZMod 2) → ZMod 2}
    {c : reedMullerCode (ZMod 2) (s : ℤ) m} (hwc : 2 * hammingDist w c.1 < 2 ^ (m - s))
    {S : Finset (Fin m)} (hS : #S = s) :
    reedMajorityBit S w =
      (reedMullerCodeBasis (ZMod 2) (s : ℤ) m).repr c
        ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS.le⟩ := by
  classical
  let G := Finset.univ.filter fun u : {j : Fin m // j ∉ S} → ZMod 2 ↦
    ∀ x ∈ reedMullerFlat S u, w x = c.1 x
  let B := Finset.univ.filter fun u : {j : Fin m // j ∉ S} → ZMod 2 ↦
    ∃ x ∈ reedMullerFlat S u, w x ≠ c.1 x
  have hGB : #G + #B = 2 ^ (m - s) := by
    have hnot : (Finset.univ.filter fun u : {j : Fin m // j ∉ S} → ZMod 2 ↦
        ¬ ∀ x ∈ reedMullerFlat S u, w x = c.1 x) = B := by
      ext u; simp [B]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ({j : Fin m // j ∉ S} → ZMod 2)))
      (p := fun u ↦ ∀ x ∈ reedMullerFlat S u, w x = c.1 x)
    rw [hnot, Finset.card_univ, card_compl_fun_zmod_two, hS] at hsum
    exact hsum
  have hB_le : #B ≤ hammingDist w c.1 := by
    have hex : ∀ u : {j : Fin m // j ∉ S} → ZMod 2, u ∈ B →
        ∃ x ∈ reedMullerFlat S u, w x ≠ c.1 x := fun u hu ↦ (Finset.mem_filter.mp hu).2
    let pick : ({j : Fin m // j ∉ S} → ZMod 2) → (Fin m → ZMod 2) :=
      fun u ↦ if hu : u ∈ B then Classical.choose (hex u hu) else 0
    have hpick_mem : ∀ u ∈ B, pick u ∈ reedMullerFlat S u := fun u hu ↦ by
      simp only [pick, dite_eq_left hu]
      exact (Classical.choose_spec (hex u hu)).1
    have hpick_ne : ∀ u ∈ B, w (pick u) ≠ c.1 (pick u) := fun u hu ↦ by
      simp only [pick, dite_eq_left hu]
      exact (Classical.choose_spec (hex u hu)).2
    have hpick_inj : Set.InjOn pick B := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (pairwiseDisjoint_reedMullerFlat S hne)
        (hpick_mem u₁ hu₁) (heq ▸ hpick_mem u₂ hu₂)
    have hle : #B ≤ #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦ w x ≠ c.1 x) :=
      Finset.card_le_card_of_injOn pick
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_ne u hu⟩) hpick_inj
    simpa [hammingDist] using hle
  have hG_sum : ∀ u ∈ G, ∑ x ∈ reedMullerFlat S u, w x =
      (reedMullerCodeBasis (ZMod 2) (s : ℤ) m).repr c
        ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS.le⟩ := by
    intro u hu
    rw [← sum_reedMullerFlat_eq_repr c hS u]
    exact Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hu).2 x hx
  let votes := Finset.univ.filter fun u : {j : Fin m // j ∉ S} → ZMod 2 ↦
    ∑ x ∈ reedMullerFlat S u, w x = 1
  let b := (reedMullerCodeBasis (ZMod 2) (s : ℤ) m).repr c
    ⟨indicatorExponent S, indicatorExponent_mem_zmod_two S hS.le⟩
  have hz2 : b = 0 ∨ b = 1 := zmod_two_eq_zero_or_one b
  change (if 2 ^ (m - #S) < 2 * #votes then (1 : ZMod 2) else 0) = b
  rw [hS]
  rcases hz2 with hb0 | hb1
  · have hv_sub : votes ⊆ B := by
      intro u hu
      by_contra huB
      have huG : u ∈ G := by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnot
        push Not at hnot
        exact huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      have h1 : ∑ x ∈ reedMullerFlat S u, w x = 1 := (Finset.mem_filter.mp hu).2
      have h0 : ∑ x ∈ reedMullerFlat S u, w x = 0 := (hG_sum u huG).trans hb0
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hv_lt : 2 * #votes < 2 ^ (m - s) :=
      (Nat.mul_le_mul_left 2 ((Finset.card_le_card hv_sub).trans hB_le)).trans_lt hwc
    rw [ite_eq_right (Nat.not_lt.mpr hv_lt.le), hb0]
  · have hG_sub : G ⊆ votes := fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hG_sum u hu).trans hb1⟩
    have hlt : 2 ^ (m - s) < 2 * #votes := by
      have hG_gt : 2 ^ (m - s) < 2 * #G := by omega
      exact hG_gt.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hG_sub))
    rw [ite_eq_left hlt, hb1]

/-- Reed's recursive majority-logic decoder peeling from degree `s` down to `0`: at degree `s`,
computes the homogeneous degree-`s` estimate from `reedMajorityBit` on all `s`-element subsets
and subtracts it before recursing to `s - 1`. -/
def reedMajorityPeel {m : ℕ} :
    (s : ℕ) → s ≤ m → ((Fin m → ZMod 2) → ZMod 2) → ((Fin m → ZMod 2) → ZMod 2)
  | 0, _, w =>
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 0,
      reedMajorityBit S w • monomialFun (ZMod 2) (indicatorExponent S)
  | s + 1, hs, w =>
    let topPart : (Fin m → ZMod 2) → ZMod 2 :=
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (s + 1),
        reedMajorityBit S w • monomialFun (ZMod 2) (indicatorExponent S)
    topPart + reedMajorityPeel s (Nat.le_of_succ_le hs) (w - topPart)

/-- Base equation of `Coding.reedMajorityPeel` at degree `0`. -/
@[simp]
theorem reedMajorityPeel_zero {m : ℕ} (h0 : 0 ≤ m) (w : (Fin m → ZMod 2) → ZMod 2) :
    reedMajorityPeel 0 h0 w =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 0,
        reedMajorityBit S w • monomialFun (ZMod 2) (indicatorExponent S) :=
  rfl

/-- Recursive step equation of `Coding.reedMajorityPeel` at degree `s + 1`. -/
theorem reedMajorityPeel_succ {m s : ℕ} (hs : s + 1 ≤ m) (w : (Fin m → ZMod 2) → ZMod 2) :
    reedMajorityPeel (s + 1) hs w =
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (s + 1),
        reedMajorityBit S w • monomialFun (ZMod 2) (indicatorExponent S)) +
        reedMajorityPeel s (Nat.le_of_succ_le hs)
          (w - ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (s + 1),
            reedMajorityBit S w • monomialFun (ZMod 2) (indicatorExponent S)) :=
  rfl

private lemma layer_mem_reedMullerCode {m s : ℕ} (f : Finset (Fin m) → ZMod 2) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      f S • monomialFun (ZMod 2) (indicatorExponent S)) ∈ reedMullerCode (ZMod 2) (s : ℤ) m := by
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
  have hcard : #S = s := (Finset.mem_powersetCard.mp hS).2
  refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
  · rw [mem_reducedExponents_iff, ZMod.card]
    intro j; simp [indicatorExponent_apply]; split_ifs <;> omega
  · rw [← Nat.cast_sum, sum_indicatorExponent, hcard]

/-- For every received word `w`, `reedMajorityPeel s hs w` is a valid codeword of
`reedMullerCode (ZMod 2) (s : ℤ) m`. -/
theorem reedMajorityPeel_mem_reedMullerCode {m s : ℕ} (hs : s ≤ m)
    (w : (Fin m → ZMod 2) → ZMod 2) :
    reedMajorityPeel s hs w ∈ reedMullerCode (ZMod 2) (s : ℤ) m := by
  induction s generalizing w with
  | zero =>
    rw [reedMajorityPeel_zero]
    exact layer_mem_reedMullerCode _
  | succ s ih =>
    rw [reedMajorityPeel_succ]
    refine Submodule.add_mem _ (layer_mem_reedMullerCode _) ?_
    exact reedMullerCode_mono (ZMod 2) (by omega) m (ih (Nat.le_of_succ_le hs) _)

private lemma sub_top_layer_mem_reedMullerCode {m s : ℕ}
    (c : reedMullerCode (ZMod 2) (s : ℤ) m) :
    (c : (Fin m → ZMod 2) → ZMod 2) -
      (∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard s).attach,
        (reedMullerCodeBasis (ZMod 2) (s : ℤ) m).repr c
          ⟨indicatorExponent S.1,
            indicatorExponent_mem_zmod_two S.1 (Finset.mem_powersetCard.mp S.2).2.le⟩ •
          monomialFun (ZMod 2) (indicatorExponent S.1)) ∈
      reedMullerCode (ZMod 2) ((s : ℤ) - 1) m := by
  classical
  let b := reedMullerCodeBasis (ZMod 2) (s : ℤ) m
  let deg : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (s : ℤ) m} → ℕ :=
    fun i ↦ ∑ j : Fin m, i.1 j
  have hdeg_le : ∀ i, deg i ≤ s := fun i ↦ by
    have h := (mem_reducedExponentsLE_iff.mp i.2).2
    rw [← Nat.cast_sum] at h
    exact Int.ofNat_le.mp h
  have hsplit : (c : (Fin m → ZMod 2) → ZMod 2) =
      (∑ i ∈ Finset.univ.filter fun i ↦ deg i = s,
        b.repr c i • monomialFun (ZMod 2) i.1) +
      (∑ i ∈ Finset.univ.filter fun i ↦ deg i < s,
        b.repr c i • monomialFun (ZMod 2) i.1) := by
    have hc_sum := congrArg Subtype.val (b.sum_repr c)
    rw [← hc_sum, Submodule.coe_sum]
    have hdisj : Disjoint (Finset.univ.filter fun i ↦ deg i = s)
        (Finset.univ.filter fun i ↦ deg i < s) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (Finset.univ.filter fun i ↦ deg i = s) ∪
        (Finset.univ.filter fun i ↦ deg i < s) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hdeg_le i
      omega
    rw [← Finset.sum_union hdisj, hunion]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, coe_reedMullerCodeBasis_apply]
  have htop_eq :
      (∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard s).attach,
        b.repr c ⟨indicatorExponent S.1,
          indicatorExponent_mem_zmod_two S.1 (Finset.mem_powersetCard.mp S.2).2.le⟩ •
          monomialFun (ZMod 2) (indicatorExponent S.1)) =
      ∑ i ∈ Finset.univ.filter fun i ↦ deg i = s,
        b.repr c i • monomialFun (ZMod 2) i.1 := by
    refine Finset.sum_bij
      (fun S _ ↦ ⟨indicatorExponent S.1,
        indicatorExponent_mem_zmod_two S.1 (Finset.mem_powersetCard.mp S.2).2.le⟩)
      (fun S _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [deg, (Finset.mem_powersetCard.mp S.2).2]⟩)
      (fun S₁ _ S₂ _ h ↦ Subtype.ext (indicatorExponent_injective (congrArg Subtype.val h)))
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    have hdeg_eq : deg i = s := (Finset.mem_filter.mp hi).2
    have hi_red : i.1 ∈ reducedExponents 2 m := by
      rw [mem_reducedExponents_iff]
      exact fun j ↦ ((mem_reducedExponentsLE_iff.mp i.2).1 j).trans_eq (ZMod.card 2)
    let S := Finset.univ.filter fun j : Fin m ↦ i.1 j = 1
    have hS_ind : indicatorExponent S = i.1 := eq_indicatorExponent_of_mem_reducedExponents hi_red
    have hS_card : #S = s := by rw [← sum_indicatorExponent S, hS_ind]; exact hdeg_eq
    have hS_mem : S ∈ (Finset.univ : Finset (Fin m)).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
    exact ⟨⟨S, hS_mem⟩, Finset.mem_attach _ _, Subtype.ext hS_ind⟩
  rw [hsplit, htop_eq, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  have hlt : deg i < s := (Finset.mem_filter.mp hi).2
  refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
  · rw [mem_reducedExponents_iff]
    exact (mem_reducedExponentsLE_iff.mp i.2).1
  · rw [← Nat.cast_sum]
    change (deg i : ℤ) ≤ (s : ℤ) - 1
    omega

/-- **Correctness of Reed's majority-logic peeling decoder**: if `c ∈ reedMullerCode (ZMod 2)
(r : ℤ) m` (`r ≤ m`) and `2 * hammingDist w c < 2 ^ (m - r)`, then
`reedMajorityPeel r hrm w = c`. -/
theorem reedMajorityPeel_eq_of_dist_lt {r m : ℕ} (hrm : r ≤ m)
    {w c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m)
    (hwc : 2 * hammingDist w c < 2 ^ (m - r)) :
    reedMajorityPeel r hrm w = c := by
  induction r generalizing w c with
  | zero =>
    rw [reedMajorityPeel_zero]
    have htop_eq :
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 0,
          reedMajorityBit S w • monomialFun (ZMod 2) (indicatorExponent S)) =
        ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard 0).attach,
          (reedMullerCodeBasis (ZMod 2) ((0 : ℕ) : ℤ) m).repr ⟨c, hc⟩
            ⟨indicatorExponent S.1,
              indicatorExponent_mem_zmod_two S.1 (Finset.mem_powersetCard.mp S.2).2.le⟩ •
            monomialFun (ZMod 2) (indicatorExponent S.1) := by
      rw [← Finset.sum_attach ((Finset.univ : Finset (Fin m)).powersetCard 0)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hcard : #S.1 = 0 := (Finset.mem_powersetCard.mp S.2).2
      rw [reedMajorityBit_eq_repr (c := ⟨c, hc⟩) hwc hcard]
    have hsub := sub_top_layer_mem_reedMullerCode ⟨c, hc⟩
    change c - _ ∈ _ at hsub
    rw [← htop_eq, Nat.cast_zero, zero_sub, reedMullerCode_neg_one, Submodule.mem_bot,
      sub_eq_zero] at hsub
    exact hsub.symm
  | succ r ih =>
    rw [reedMajorityPeel_succ]
    let topPart : (Fin m → ZMod 2) → ZMod 2 :=
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard (r + 1),
        reedMajorityBit S w • monomialFun (ZMod 2) (indicatorExponent S)
    have htop_eq :
        topPart =
        ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard (r + 1)).attach,
          (reedMullerCodeBasis (ZMod 2) ((r + 1 : ℕ) : ℤ) m).repr ⟨c, hc⟩
            ⟨indicatorExponent S.1,
              indicatorExponent_mem_zmod_two S.1 (Finset.mem_powersetCard.mp S.2).2.le⟩ •
            monomialFun (ZMod 2) (indicatorExponent S.1) := by
      dsimp only [topPart]
      rw [← Finset.sum_attach ((Finset.univ : Finset (Fin m)).powersetCard (r + 1))]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hcard : #S.1 = r + 1 := (Finset.mem_powersetCard.mp S.2).2
      rw [reedMajorityBit_eq_repr (c := ⟨c, hc⟩) hwc hcard]
    have hc_rem : c - topPart ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
      have hsub := sub_top_layer_mem_reedMullerCode ⟨c, hc⟩
      change c - _ ∈ _ at hsub
      rw [← htop_eq, show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega] at hsub
      exact hsub
    have hdist : hammingDist (w - topPart) (c - topPart) = hammingDist w c := by
      simp only [hammingDist]
      congr 1; ext x; simp
    have hpow : 2 ^ (m - (r + 1)) ≤ 2 ^ (m - r) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hrec := ih (Nat.le_of_succ_le hrm) (w := w - topPart) hc_rem (by omega)
    change topPart + reedMajorityPeel r (Nat.le_of_succ_le hrm) (w - topPart) = c
    rw [hrec, add_sub_cancel]

/-- Reed's bounded-distance majority-logic decoder for $\mathcal{R}_2(r, m)$ ($r \le m$): returns
`some (reedMajorityPeel r hrm w)` when `2 * hammingDist w (reedMajorityPeel r hrm w) < 2 ^ (m - r)`,
and `none` otherwise. -/
def reedMajorityDecode (r m : ℕ) (hrm : r ≤ m) (w : (Fin m → ZMod 2) → ZMod 2) :
    Option ((Fin m → ZMod 2) → ZMod 2) :=
  let c := reedMajorityPeel r hrm w
  if 2 * hammingDist w c < 2 ^ (m - r) then some c else none

/-- Definitional formula for `Coding.reedMajorityDecode`. -/
theorem reedMajorityDecode_def (r m : ℕ) (hrm : r ≤ m) (w : (Fin m → ZMod 2) → ZMod 2) :
    reedMajorityDecode r m hrm w =
      let c := reedMajorityPeel r hrm w
      if 2 * hammingDist w c < 2 ^ (m - r) then some c else none :=
  (rfl)

/-- Every successful output `some c` of `reedMajorityDecode r m hrm w` is a valid codeword in
`reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem reedMajorityDecode_mem {r m : ℕ} {hrm : r ≤ m} {w c : (Fin m → ZMod 2) → ZMod 2}
    (hdec : reedMajorityDecode r m hrm w = some c) :
    c ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  rw [reedMajorityDecode_def] at hdec
  dsimp only at hdec
  split_ifs at hdec with hlt
  injection hdec with hc
  rw [← hc]
  exact reedMajorityPeel_mem_reedMullerCode hrm w

/-- Every successful output `some c` of `reedMajorityDecode r m hrm w` satisfies the
bounded-distance guarantee `2 * hammingDist w c < 2 ^ (m - r)`. -/
theorem hammingDist_lt_of_reedMajorityDecode_eq_some {r m : ℕ} {hrm : r ≤ m}
    {w c : (Fin m → ZMod 2) → ZMod 2} (hdec : reedMajorityDecode r m hrm w = some c) :
    2 * hammingDist w c < 2 ^ (m - r) := by
  rw [reedMajorityDecode_def] at hdec
  dsimp only at hdec
  split_ifs at hdec with hlt
  injection hdec with hc
  rwa [← hc]

/-- If `c ∈ reedMullerCode (ZMod 2) (r : ℤ) m` lies strictly within half the minimum distance
of `w` (`2 * hammingDist w c < 2 ^ (m - r)`), then `reedMajorityDecode r m hrm w = some c`. -/
theorem reedMajorityDecode_eq_some_of_dist_lt {r m : ℕ} (hrm : r ≤ m)
    {w c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMullerCode (ZMod 2) (r : ℤ) m)
    (hwc : 2 * hammingDist w c < 2 ^ (m - r)) :
    reedMajorityDecode r m hrm w = some c := by
  rw [reedMajorityDecode_def]
  dsimp only
  rw [reedMajorityPeel_eq_of_dist_lt hrm hc hwc, ite_eq_left hwc]

/-- If every codeword of `reedMullerCode (ZMod 2) (r : ℤ) m` has `2 ^ (m - r) ≤ 2 * hammingDist
w c`, then `reedMajorityDecode r m hrm w = none`. -/
theorem reedMajorityDecode_eq_none_of_forall_dist_ge {r m : ℕ} (hrm : r ≤ m)
    {w : (Fin m → ZMod 2) → ZMod 2}
    (hw : ∀ c ∈ reedMullerCode (ZMod 2) (r : ℤ) m, 2 ^ (m - r) ≤ 2 * hammingDist w c) :
    reedMajorityDecode r m hrm w = none := by
  rw [reedMajorityDecode_def]
  dsimp only
  have hle := hw _ (reedMajorityPeel_mem_reedMullerCode hrm w)
  rw [ite_eq_right (Nat.not_lt.mpr hle)]

end MajorityDecoding

/-! ### 4. Concrete witnesses for the $[8, 4, 4]_2$ code $\mathcal{R}_2(1, 3)$ -/

section ConcreteWitnesses

/-- The first-order binary Reed–Muller code `reedMullerCode (ZMod 2) 1 3` has minimum Hamming
distance `4`. -/
theorem hammingMinDist_reedMullerCode_zmod_two_one_three :
    (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 := by
  simpa using hammingMinDist_reedMullerCode_zmod_two 1 3 (by decide)

/-- Positive $m = 3, r = 1$ decoding witness: corrupting the nonzero codeword
$c(x) = x_0 \in \mathcal{R}_2(1, 3)$ (of weight `4`) at a single coordinate gives `hammingDist w c
= 1` and `reedMajorityDecode 1 3 _ w = some c`. -/
theorem reedMajorityDecode_zmod_two_one_three_some :
    let c : (Fin 3 → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) (indicatorExponent {0})
    let w : (Fin 3 → ZMod 2) → ZMod 2 := c + Pi.single 0 1
    c ∈ reedMullerCode (ZMod 2) 1 3 ∧ c ≠ 0 ∧ hammingNorm c = 4 ∧
      reedMajorityDecode 1 3 (by decide) w = some c := by
  intro c w
  have hc_mem : c ∈ reedMullerCode (ZMod 2) 1 3 := by
    refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
    · rw [mem_reducedExponents_iff, ZMod.card]
      intro j; simp [indicatorExponent_apply]; split_ifs <;> omega
    · rw [← Nat.cast_sum, sum_indicatorExponent]; decide
  have hc_norm : hammingNorm c = 4 := by
    simpa [c] using hammingNorm_monomialFun_indicatorExponent (m := 3) {0}
  have hc_ne : c ≠ 0 := fun h ↦ by rw [h, hammingNorm_zero] at hc_norm; omega
  have hdist : hammingDist w c = 1 := by
    have hfilt : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ w x ≠ c x) = {0} := by
      ext x
      by_cases hx : x = 0
      · subst hx; simp [w]
      · simp [w, hx]
    rw [hammingDist, hfilt, Finset.card_singleton]
  exact ⟨hc_mem, hc_ne, hc_norm,
    reedMajorityDecode_eq_some_of_dist_lt (by decide) hc_mem (by rw [hdist]; decide)⟩

private lemma dist_x0_x1_affine_zmod_two (a0 a1 a2 a3 : ZMod 2) :
    4 ≤ 2 * hammingDist (fun x : Fin 3 → ZMod 2 ↦ x 0 * x 1)
      (a0 • (fun _ ↦ 1) + a1 • (fun x ↦ x 0) + a2 • (fun x ↦ x 1) + a3 • (fun x ↦ x 2)) := by
  revert a0 a1 a2 a3; decide

/-- Negative $m = 3, r = 1$ decoding witness: the degree-$2$ monomial $w(x) = x_0 x_1$ lies at
Hamming distance at least `2` from every codeword in $\mathcal{R}_2(1, 3)$, so
`reedMajorityDecode 1 3 _ w = none`. -/
theorem reedMajorityDecode_zmod_two_one_three_none :
    let w : (Fin 3 → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) (indicatorExponent {0, 1})
    (∀ c ∈ reedMullerCode (ZMod 2) 1 3, 4 ≤ 2 * hammingDist w c) ∧
      reedMajorityDecode 1 3 (by decide) w = none := by
  classical
  intro w
  have hdist : ∀ c ∈ reedMullerCode (ZMod 2) 1 3, 4 ≤ 2 * hammingDist w c := by
    intro c hc
    let b := reedMullerCodeBasis (ZMod 2) (1 : ℤ) 3
    have hc_sum : ↑(∑ i, b.repr ⟨c, hc⟩ i • b i) = c :=
      congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
    let i0 : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (1 : ℤ) 3} :=
      ⟨![0, 0, 0], by rw [mem_reducedExponentsLE_iff, ZMod.card]; decide⟩
    let i1 : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (1 : ℤ) 3} :=
      ⟨![1, 0, 0], by rw [mem_reducedExponentsLE_iff, ZMod.card]; decide⟩
    let i2 : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (1 : ℤ) 3} :=
      ⟨![0, 1, 0], by rw [mem_reducedExponentsLE_iff, ZMod.card]; decide⟩
    let i3 : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (1 : ℤ) 3} :=
      ⟨![0, 0, 1], by rw [mem_reducedExponentsLE_iff, ZMod.card]; decide⟩
    let a0 := b.repr ⟨c, hc⟩ i0
    let a1 := b.repr ⟨c, hc⟩ i1
    let a2 := b.repr ⟨c, hc⟩ i2
    let a3 := b.repr ⟨c, hc⟩ i3
    have hc_eq : c = a0 • monomialFun (ZMod 2) i0.1 + a1 • monomialFun (ZMod 2) i1.1 +
        a2 • monomialFun (ZMod 2) i2.1 + a3 • monomialFun (ZMod 2) i3.1 := by
      have huniv : (Finset.univ : Finset
          {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (1 : ℤ) 3}) =
          {i0, i1, i2, i3} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases mem_reducedExponentsLE_iff.mp i.2 with ⟨hlt, hsum⟩
        rw [Fin.sum_univ_three] at hsum
        have h0 : i.1 0 < 2 := (hlt 0).trans_eq (ZMod.card 2)
        have h1 : i.1 1 < 2 := (hlt 1).trans_eq (ZMod.card 2)
        have h2 : i.1 2 < 2 := (hlt 2).trans_eq (ZMod.card 2)
        have hs : i.1 0 + i.1 1 + i.1 2 ≤ 1 := by omega
        interval_cases h0v : i.1 0 <;> interval_cases h1v : i.1 1 <;> interval_cases h2v : i.1 2
        · left; ext j; fin_cases j <;> simp [i0, h0v, h1v, h2v]
        · right; right; right; ext j; fin_cases j <;> simp [i3, h0v, h1v, h2v]
        · right; right; left; ext j; fin_cases j <;> simp [i2, h0v, h1v, h2v]
        · omega
        · right; left; ext j; fin_cases j <;> simp [i1, h0v, h1v, h2v]
        · omega
        · omega
        · omega
      rw [← hc_sum, Submodule.coe_sum, huniv]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Submodule.coe_smul_of_tower, coe_reedMullerCodeBasis_apply, add_assoc, a0, a1,
        a2, a3, b]
    rw [hc_eq]
    have hw_eq : w = fun x ↦ x 0 * x 1 := by
      ext x
      simp [w, monomialFun_apply, indicatorExponent_apply, Fin.prod_univ_three]
    have hm0 : monomialFun (ZMod 2) i0.1 = fun _ ↦ 1 := by
      ext x; simp [monomialFun_apply, i0, Fin.prod_univ_three]
    have hm1 : monomialFun (ZMod 2) i1.1 = fun x ↦ x 0 := by
      ext x; simp [monomialFun_apply, i1, Fin.prod_univ_three]
    have hm2 : monomialFun (ZMod 2) i2.1 = fun x ↦ x 1 := by
      ext x; simp [monomialFun_apply, i2, Fin.prod_univ_three]
    have hm3 : monomialFun (ZMod 2) i3.1 = fun x ↦ x 2 := by
      ext x; simp [monomialFun_apply, i3, Fin.prod_univ_three]
    rw [hw_eq, hm0, hm1, hm2, hm3]
    exact dist_x0_x1_affine_zmod_two a0 a1 a2 a3
  exact ⟨hdist, reedMajorityDecode_eq_none_of_forall_dist_ge (by decide) hdist⟩

end ConcreteWitnesses

end Coding
