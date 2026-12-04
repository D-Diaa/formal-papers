module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoBidegree

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoReflection
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoPoly
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Hilbert Series Factorization and Bidegree `(2, 2)` Bound for Rank-Two Nichols Algebras

Using Heckenberger's reflection invariance for finite-dimensional rank-`2` diagonal Nichols
algebras (`RankTwoReflection`), this module establishes the exact PBW-type Hilbert polynomial
factorization

$$H_{B(q)}(X_0, X_1) = \prod_{k=0}^{L} \sum_{s=0}^{N_k - 1} (X_0^{x_k} X_1^{y_k})^s$$

over primitive pairwise-distinct positive root directions `(x_k, y_k) ∈ ℕ × ℕ` with `N_k ≥ 2`,
via pairwise coprime divisibility in the UFD `MvPolynomial (Fin 2) ℚ`, and deduces the sharp
universal bidegree-`(2, 2)` bound

$$\dim_K B(q)_{(2, 2)} \le 5$$

for every finite-dimensional rank-`2` diagonal Nichols algebra over any field `K`.

## Main declarations

- `NicholsAlgebra.finrank_nicholsBidegSubmodule_zero_right`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_zero_left`: exact axis dimensions.
- `NicholsAlgebra.finrank_nicholsBidegSubmodule_two_two_le_five`: universal bound
  `Module.finrank K (nicholsBidegSubmodule (valMatrix q) (2, 2)) ≤ 5` for every
  finite-dimensional rank-`2` diagonal Nichols algebra.

## Source correspondence

- Heckenberger, *Classification of arithmetic root systems*, Adv. Math. 220 (2009), 59–124;
  Hilbert series factorization from alternating Weyl groupoid reflections.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra


/-! ### 3. Axis dimensions and signed bidegree dimension function -/

section AxisAndHilbert

variable {K : Type*} [Field K]

/-- Exact dimension of the `0`-axis bidegree component `(a, 0)` of `NicholsAlgebra q`. -/
theorem finrank_nicholsBidegSubmodule_zero_right (q : Matrix (Fin 2) (Fin 2) K) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (q 0 0) = (N₀ : ℕ∞)) (a : ℕ) :
    Module.finrank K (nicholsBidegSubmodule q (a, 0)) = if a < N₀ then 1 else 0 := by
  have hpow_list : ∀ n : ℕ, (FreeMonoid.of (0 : Fin 2) ^ n).toList = List.replicate n 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', FreeMonoid.toList_mul, ih]; rfl
  have hword : ∀ w : FreeMonoid (Fin 2), wordBideg w = (a, 0) → w = FreeMonoid.of 0 ^ a := by
    intro w hw
    have h0 : w.toList.count 0 = a := congrArg Prod.fst hw
    have h1 : w.toList.count 1 = 0 := congrArg Prod.snd hw
    have hall0 : ∀ x ∈ w.toList, x = 0 := fun x hx ↦ by
      rcases fin2_eq_zero_or_one x with rfl | rfl
      · rfl
      · exact absurd (List.count_pos_iff.mpr hx) (by omega)
    have hlen : w.toList.length = a := by
      have hcnt : w.toList.count 0 = w.toList.length :=
        List.count_eq_length.mpr (fun x hx ↦ by simp [hall0 x hx])
      omega
    have hlist : w.toList = List.replicate a (0 : Fin 2) :=
      List.eq_replicate_iff.mpr ⟨hlen, hall0⟩
    exact FreeMonoid.ext_iff.mpr (hlist.trans (hpow_list a).symm)
  have hspan : nicholsBidegSubmodule q (a, 0) = Submodule.span K {ι q 0 ^ a} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
      have hu_eq : u = FreeAlgebra.coeff K (FreeMonoid.of 0 ^ a) u •
          FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.of 0 ^ a) := by
        apply FreeAlgebra.ext_coeff
        intro w
        by_cases hwb : wordBideg w = (a, 0)
        · rw [hword w hwb, map_smul, smul_eq_mul, FreeAlgebra.coeff_basisFreeMonoid_self, mul_one]
        · rw [hu w hwb, map_smul, smul_eq_mul]
          have hne : FreeMonoid.of 0 ^ a ≠ w := fun h ↦ hwb (by
            rw [← h, wordBideg_def, hpow_list a]
            ext
            · simp
            · exact List.count_eq_zero.mpr (by simp))
          rw [FreeAlgebra.coeff_basisFreeMonoid_of_ne hne, mul_zero]
      have hbasis : mk q (FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.of 0 ^ a)) =
          ι q 0 ^ a := by
        rw [TauCeti.basisFreeMonoid_apply, hpow_list a, List.map_replicate, List.prod_replicate,
          map_pow, mk_ι]
      rw [hu_eq, map_smul, hbasis]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ι_zero_pow_mem_nicholsBidegSubmodule q a
  rw [hspan]
  split_ifs with hlt
  · have hne : ι q 0 ^ a ≠ 0 := by
      rw [ne_eq, ι_pow_eq_zero_iff]
      exact qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe hN₀ hlt
    let f : K →ₗ[K] Submodule.span K {ι q 0 ^ a} :=
      { toFun := fun c ↦ ⟨c • ι q 0 ^ a, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ _)
        map_smul' := fun r c ↦ Subtype.ext (by
          change (r * c) • ι q 0 ^ a = r • (c • ι q 0 ^ a)
          exact mul_smul r c _) }
    let e : K ≃ₗ[K] Submodule.span K {ι q 0 ^ a} :=
      LinearEquiv.ofBijective f
        ⟨fun c₁ c₂ h ↦ by
          by_contra hne_c
          have hval : c₁ • ι q 0 ^ a = c₂ • ι q 0 ^ a := congrArg Subtype.val h
          have hsub : (c₁ - c₂) • ι q 0 ^ a = 0 := by
            have hadd : c₂ • ι q 0 ^ a + (c₁ - c₂) • ι q 0 ^ a = c₂ • ι q 0 ^ a + 0 := by
              rw [← add_smul, add_sub_cancel, add_zero, hval]
            exact add_left_cancel hadd
          have hd : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne_c
          have hv : ι q 0 ^ a = 0 := by
            calc ι q 0 ^ a = (1 : K) • ι q 0 ^ a := (one_smul K _).symm
              _ = ((c₁ - c₂)⁻¹ * (c₁ - c₂)) • ι q 0 ^ a := by rw [inv_mul_cancel₀ hd]
              _ = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • ι q 0 ^ a) := mul_smul _ _ _
              _ = 0 := by rw [hsub, smul_zero]
          exact hne hv,
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
           exact ⟨c, rfl⟩⟩
    rw [← e.finrank_eq, Module.finrank_self]
  · have hz : ι q 0 ^ a = 0 := by
      have hle : N₀ ≤ a := by omega
      rw [← Nat.add_sub_of_le hle, pow_add, ι_pow_eq_zero_of_quantumTruncOrder_eq_coe q hN₀,
        zero_mul]
    rw [hz, Submodule.span_zero_singleton, finrank_bot]

/-- Exact dimension of the `1`-axis bidegree component `(0, b)` of `NicholsAlgebra q`. -/
theorem finrank_nicholsBidegSubmodule_zero_left (q : Matrix (Fin 2) (Fin 2) K) {N₁ : ℕ}
    (hN₁ : quantumTruncOrder (q 1 1) = (N₁ : ℕ∞)) (b : ℕ) :
    Module.finrank K (nicholsBidegSubmodule q (0, b)) = if b < N₁ then 1 else 0 := by
  have hsw := finrank_nicholsBidegSubmodule_swapBraiding q b 0
  rw [← hsw]
  exact finrank_nicholsBidegSubmodule_zero_right (swapBraiding q)
    (by simpa [swapBraiding_apply] using hN₁) b

private theorem quantumTruncOrder_one_lt_top_of_finite (q : Matrix (Fin 2) (Fin 2) K)
    [Module.Finite K (NicholsAlgebra q)] : quantumTruncOrder (q 1 1) < ⊤ := by
  have hsw : Module.Finite K (NicholsAlgebra (swapBraiding q)) :=
    finite_nicholsAlgebra_swapBraiding q
  have := @quantumTruncOrder_zero_lt_top_of_finite K _ (swapBraiding q) hsw
  simpa [swapBraiding_apply] using this

private theorem finrank_nicholsBidegSubmodule_reflectBraiding_one_of_lt
    (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₁ : ℕ}
    (hN₁ : quantumTruncOrder (valMatrix q 1 1) = (N₁ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (a b : ℕ)
    (hab : N₁ - 1 + rootStringLen (valMatrix q) 1 0 * a < b) :
    let m₁ := rootStringLen (valMatrix q) 1 0
    let c₁ : Fin 2 → ℤ := fun i ↦ if i = 1 then 2 else -(m₁ : ℤ)
    Module.finrank K (nicholsBidegSubmodule (valMatrix (reflectBraiding 1 c₁ q)) (a, b)) = 0 := by
  intro m₁ c₁
  have hfin_sw : Module.Finite K (NicholsAlgebra (valMatrix (swapBraiding q))) := by
    rw [valMatrix_swapBraiding]
    exact finite_nicholsAlgebra_swapBraiding (valMatrix q)
  have hm : rootStringLen (valMatrix (swapBraiding q)) 0 1 = m₁ := by
    rw [valMatrix_swapBraiding, rootStringLen_swapBraiding]
  have hN₁' : quantumTruncOrder (valMatrix (swapBraiding q) 0 0) = (N₁ : ℕ∞) := by
    simpa [valMatrix_swapBraiding, swapBraiding_apply] using hN₁
  have hzero := @finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_lt K _ (swapBraiding q) N₁
    hN₁' hfin_sw b a (by rwa [hm])
  dsimp only at hzero
  have heq : swapBraiding (reflectBraiding 1 c₁ q) =
      reflectBraiding 0
        (fun i : Fin 2 ↦
          if i = 0 then 2 else -(rootStringLen (valMatrix (swapBraiding q)) 0 1 : ℤ))
        (swapBraiding q) := by
    rw [swapBraiding_reflectBraiding_one]
    congr 1; ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [c₁, hm]
  rw [← heq, valMatrix_swapBraiding, finrank_nicholsBidegSubmodule_swapBraiding] at hzero
  exact hzero

private noncomputable def bidegDim (q : Matrix (Fin 2) (Fin 2) Kˣ) (d : ℤ × ℤ) : ℕ :=
  if 0 ≤ d.1 ∧ 0 ≤ d.2 then
    Module.finrank K (nicholsBidegSubmodule (valMatrix q) (d.1.toNat, d.2.toNat))
  else 0

private theorem bidegDim_nat (q : Matrix (Fin 2) (Fin 2) Kˣ) (a b : ℕ) :
    bidegDim q (a, b) = Module.finrank K (nicholsBidegSubmodule (valMatrix q) (a, b)) := by
  simp [bidegDim]

private theorem bidegDim_eq_zero_of_neg (q : Matrix (Fin 2) (Fin 2) Kˣ) {d : ℤ × ℤ}
    (hd : d.1 < 0 ∨ d.2 < 0) : bidegDim q d = 0 := by
  have hnot : ¬ (0 ≤ d.1 ∧ 0 ≤ d.2) := by omega
  simp [bidegDim, hnot]

private theorem bidegDim_reflect_zero (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (u v : ℤ) :
    let m := rootStringLen (valMatrix q) 0 1
    let c : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else -(m : ℤ)
    bidegDim (reflectBraiding 0 c q) (u, v) =
      bidegDim q ((N₀ - 1 : ℕ) + (m : ℤ) * v - u, v) := by
  intro m c
  by_cases hv : 0 ≤ v
  · by_cases hu : 0 ≤ u
    · set a := u.toNat
      set b := v.toNat
      have hua : (a : ℤ) = u := Int.toNat_of_nonneg hu
      have hvb : (b : ℤ) = v := Int.toNat_of_nonneg hv
      rw [← hua, ← hvb, bidegDim_nat]
      by_cases hle : a ≤ N₀ - 1 + m * b
      · have hnn : ((N₀ - 1 : ℕ) : ℤ) + (m : ℤ) * (b : ℤ) - (a : ℤ) =
            ((N₀ - 1 + m * b - a : ℕ) : ℤ) := by omega
        rw [hnn, bidegDim_nat]
        exact finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_le q hN₀ a b hle
      · have hgt : N₀ - 1 + rootStringLen (valMatrix q) 0 1 * b < a := by
          change ¬ (a ≤ N₀ - 1 + rootStringLen (valMatrix q) 0 1 * b) at hle; omega
        rw [finrank_nicholsBidegSubmodule_reflectBraiding_zero_of_lt q hN₀ a b hgt]
        exact (bidegDim_eq_zero_of_neg q (Or.inl (by omega))).symm
    · rw [bidegDim_eq_zero_of_neg _ (Or.inl (by omega))]
      set b := v.toNat
      have hvb : (b : ℤ) = v := Int.toNat_of_nonneg hv
      have hpos : 0 ≤ ((N₀ - 1 : ℕ) : ℤ) + (m : ℤ) * v - u := by nlinarith
      set a' := (((N₀ - 1 : ℕ) : ℤ) + (m : ℤ) * v - u).toNat
      have ha' : (a' : ℤ) = ((N₀ - 1 : ℕ) : ℤ) + (m : ℤ) * v - u := Int.toNat_of_nonneg hpos
      rw [← ha', ← hvb, bidegDim_nat]
      have hlt : N₀ - 1 + m * b < a' := by nlinarith
      exact (finrank_nicholsBidegSubmodule_eq_zero_of_lt_zero q hN₀ a' b hlt).symm
  · rw [bidegDim_eq_zero_of_neg _ (Or.inr (by omega)),
      bidegDim_eq_zero_of_neg _ (Or.inr (by omega))]

private theorem bidegDim_reflect_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₁ : ℕ}
    (hN₁ : quantumTruncOrder (valMatrix q 1 1) = (N₁ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (u v : ℤ) :
    let m₁ := rootStringLen (valMatrix q) 1 0
    let c₁ : Fin 2 → ℤ := fun i ↦ if i = 1 then 2 else -(m₁ : ℤ)
    bidegDim (reflectBraiding 1 c₁ q) (u, v) =
      bidegDim q (u, (N₁ - 1 : ℕ) + (m₁ : ℤ) * u - v) := by
  intro m₁ c₁
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · set a := u.toNat
      set b := v.toNat
      have hua : (a : ℤ) = u := Int.toNat_of_nonneg hu
      have hvb : (b : ℤ) = v := Int.toNat_of_nonneg hv
      rw [← hua, ← hvb, bidegDim_nat]
      by_cases hle : b ≤ N₁ - 1 + m₁ * a
      · have hnn : ((N₁ - 1 : ℕ) : ℤ) + (m₁ : ℤ) * (a : ℤ) - (b : ℤ) =
            ((N₁ - 1 + m₁ * a - b : ℕ) : ℤ) := by omega
        rw [hnn, bidegDim_nat]
        exact finrank_nicholsBidegSubmodule_reflectBraiding_one_of_le q hN₁ a b hle
      · have hgt : N₁ - 1 + rootStringLen (valMatrix q) 1 0 * a < b := by
          change ¬ (b ≤ N₁ - 1 + rootStringLen (valMatrix q) 1 0 * a) at hle; omega
        rw [finrank_nicholsBidegSubmodule_reflectBraiding_one_of_lt q hN₁ a b hgt]
        exact (bidegDim_eq_zero_of_neg q (Or.inr (by omega))).symm
    · rw [bidegDim_eq_zero_of_neg _ (Or.inr (by omega))]
      set a := u.toNat
      have hua : (a : ℤ) = u := Int.toNat_of_nonneg hu
      have hpos : 0 ≤ ((N₁ - 1 : ℕ) : ℤ) + (m₁ : ℤ) * u - v := by nlinarith
      set b' := (((N₁ - 1 : ℕ) : ℤ) + (m₁ : ℤ) * u - v).toNat
      have hb' : (b' : ℤ) = ((N₁ - 1 : ℕ) : ℤ) + (m₁ : ℤ) * u - v := Int.toNat_of_nonneg hpos
      rw [← hb', ← hua, bidegDim_nat]
      have hlt : N₁ - 1 + m₁ * a < b' := by nlinarith
      exact (finrank_nicholsBidegSubmodule_eq_zero_of_lt_one q hN₁ a b' hlt).symm
  · rw [bidegDim_eq_zero_of_neg _ (Or.inl (by omega)),
      bidegDim_eq_zero_of_neg _ (Or.inl (by omega))]

private theorem bidegDim_decomp_zero (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (valMatrix q 0 0) = (N₀ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    ∃ a : ℤ × ℤ → ℕ, ∀ u v : ℤ,
      bidegDim q (u, v) = ∑ s ∈ Finset.range N₀, a (u - s, v) := by
  refine ⟨fun d ↦ if 0 ≤ d.1 ∧ 0 ≤ d.2 then
      Module.finrank K (kerRightBideg (valMatrix q) (d.1.toNat, d.2.toNat)) else 0,
    fun u v ↦ ?_⟩
  by_cases hv : 0 ≤ v
  · by_cases hu : 0 ≤ u
    · set x := u.toNat
      set y := v.toNat
      have hux : (x : ℤ) = u := Int.toNat_of_nonneg hu
      have hvy : (y : ℤ) = v := Int.toNat_of_nonneg hv
      rw [← hux, ← hvy, bidegDim_nat,
        finrank_nicholsBidegSubmodule_eq_sum_kerRightBideg (valMatrix q) hN₀ x y,
        Fin.sum_univ_eq_sum_range (fun s ↦
          if s ≤ x then Module.finrank K (kerRightBideg (valMatrix q) (x - s, y)) else 0)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s ≤ x
      · have hnn : 0 ≤ (x : ℤ) - (s : ℤ) ∧ 0 ≤ (y : ℤ) := by omega
        have hsub : ((x : ℤ) - (s : ℤ)).toNat = x - s := by omega
        simp only [hs, hnn.1, hnn.2, and_self, ↓reduceIte, Int.toNat_natCast]
        rw [hsub]
      · have hnot : ¬ (0 ≤ (x : ℤ) - (s : ℤ) ∧ 0 ≤ (y : ℤ)) := by omega
        simp only [hs, hnot, ↓reduceIte]
    · rw [bidegDim_eq_zero_of_neg q (Or.inl (by omega))]
      symm
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hnot : ¬ (0 ≤ u - (s : ℤ) ∧ 0 ≤ v) := by omega
      simp only [hnot, ↓reduceIte]
  · rw [bidegDim_eq_zero_of_neg q (Or.inr (by omega))]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hnot : ¬ (0 ≤ u - (s : ℤ) ∧ 0 ≤ v) := by omega
    simp only [hnot, ↓reduceIte]

private theorem bidegDim_decomp_one (q : Matrix (Fin 2) (Fin 2) Kˣ) {N₁ : ℕ}
    (hN₁ : quantumTruncOrder (valMatrix q 1 1) = (N₁ : ℕ∞))
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    ∃ a : ℤ × ℤ → ℕ, ∀ u v : ℤ,
      bidegDim q (u, v) = ∑ s ∈ Finset.range N₁, a (u, v - s) := by
  have hfin_sw : Module.Finite K (NicholsAlgebra (valMatrix (swapBraiding q))) := by
    rw [valMatrix_swapBraiding]
    exact finite_nicholsAlgebra_swapBraiding (valMatrix q)
  have hN₁' : quantumTruncOrder (valMatrix (swapBraiding q) 0 0) = (N₁ : ℕ∞) := by
    simpa [valMatrix_swapBraiding, swapBraiding_apply] using hN₁
  obtain ⟨a', ha'⟩ := @bidegDim_decomp_zero K _ (swapBraiding q) N₁ hN₁' hfin_sw
  refine ⟨fun d ↦ a' (d.2, d.1), fun u v ↦ ?_⟩
  have hsw : bidegDim q (u, v) = bidegDim (swapBraiding q) (v, u) := by
    by_cases h : 0 ≤ u ∧ 0 ≤ v
    · simp only [bidegDim, h.1, h.2, and_self, ↓reduceIte]
      rw [valMatrix_swapBraiding]
      exact (finrank_nicholsBidegSubmodule_swapBraiding (valMatrix q) _ _).symm
    · have h' : ¬ (0 ≤ v ∧ 0 ≤ u) := fun hh ↦ h ⟨hh.2, hh.1⟩
      simp [bidegDim, h, h']
  rw [hsw, ha' v u]

private theorem exists_bidegDim_bound (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    ∃ B : ℕ, ∀ d : ℤ × ℤ, bidegDim q d ≠ 0 →
      0 ≤ d.1 ∧ 0 ≤ d.2 ∧ d.1 + d.2 ≤ (B : ℤ) := by
  obtain ⟨S, hS⟩ := (finite_bidegSupport_of_finite (valMatrix q)).exists_finset_coe
  refine ⟨S.sup (fun p : ℕ × ℕ ↦ p.1 + p.2), fun d hd ↦ ?_⟩
  have hnn : 0 ≤ d.1 ∧ 0 ≤ d.2 := by
    by_contra hnot
    exact hd (by simp [bidegDim, hnot])
  refine ⟨hnn.1, hnn.2, ?_⟩
  have hrank :
      Module.finrank K (nicholsBidegSubmodule (valMatrix q) (d.1.toNat, d.2.toNat)) ≠ 0 := by
    simpa [bidegDim, hnn] using hd
  have hne : nicholsBidegSubmodule (valMatrix q) (d.1.toNat, d.2.toNat) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hrank; exact hrank rfl
  have hmem : (d.1.toNat, d.2.toNat) ∈ S := by
    rw [← Finset.mem_coe, hS]; exact hne
  have hle : d.1.toNat + d.2.toNat ≤ S.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) :=
    Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hmem
  omega

private noncomputable def hilbertPoly (q : Matrix (Fin 2) (Fin 2) Kˣ) (B : ℕ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ a ∈ Finset.range (B + 1), ∑ b ∈ Finset.range (B + 1),
    MvPolynomial.C (bidegDim q (a, b) : ℚ) *
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)

private theorem coeff_hilbertPoly {q : Matrix (Fin 2) (Fin 2) Kˣ} {B : ℕ}
    (hB : ∀ d : ℤ × ℤ, bidegDim q d ≠ 0 → 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ d.1 + d.2 ≤ (B : ℤ))
    (a b : ℕ) :
    (hilbertPoly q B).coeff (bidegMon a b) = (bidegDim q (a, b) : ℚ) := by
  rw [hilbertPoly]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_X_zero_pow_mul_X_one_pow]
  by_cases hab : a ≤ B ∧ b ≤ B
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ ↦ by simp [ha']
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hz : bidegDim q (a, b) = 0 := by
      by_contra hne
      have h := hB (a, b) hne
      omega
    rw [hz, Nat.cast_zero]
    refine Finset.sum_eq_zero fun a' ha' ↦ Finset.sum_eq_zero fun b' hb' ↦ ?_
    have ha'l := Finset.mem_range.mp ha'
    have hb'l := Finset.mem_range.mp hb'
    have hne : ¬ (a' = a ∧ b' = b) := by omega
    simp [hne]

private theorem qPoly_dvd_hilbertPoly {q : Matrix (Fin 2) (Fin 2) Kˣ} {B N x y : ℕ}
    (hB : ∀ d : ℤ × ℤ, bidegDim q d ≠ 0 → 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ d.1 + d.2 ≤ (B : ℤ))
    (hN : 1 ≤ N)
    (g : ℤ × ℤ → ℕ)
    (hdecomp : ∀ d : ℤ × ℤ,
      bidegDim q d = ∑ s ∈ Finset.range N, g (d.1 - (s : ℤ) * x, d.2 - (s : ℤ) * y)) :
    qPoly N x y ∣ hilbertPoly q B := by
  have hg_le : ∀ d : ℤ × ℤ, g d ≤ bidegDim q d := fun d ↦ by
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun s : ℕ ↦ g (d.1 - (s : ℤ) * x, d.2 - (s : ℤ) * y))
      (fun _ _ ↦ Nat.zero_le _) h0
    simpa [hdecomp d] using hle
  let G : MvPolynomial (Fin 2) ℚ :=
    ∑ a ∈ Finset.range (B + 1), ∑ b ∈ Finset.range (B + 1),
      MvPolynomial.C (g (a, b) : ℚ) * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)
  refine ⟨G, ?_⟩
  ext m
  rw [eq_bidegMon m]
  set a := m 0
  set b := m 1
  rw [coeff_hilbertPoly hB a b, hdecomp (a, b), Nat.cast_sum]
  rw [qPoly_def, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, X_zero_pow_mul_X_one_pow,
    MvPolynomial.coeff_monomial_mul', one_mul]
  have hle_iff : bidegMon (x * s) (y * s) ≤ bidegMon a b ↔ x * s ≤ a ∧ y * s ≤ b := by
    constructor
    · intro h
      exact ⟨by simpa [bidegMon_apply_zero] using h 0,
        by simpa [bidegMon_apply_one] using h 1⟩
    · rintro ⟨hx, hy⟩ i
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        simp [bidegMon_apply_zero, bidegMon_apply_one, hx, hy]
  split_ifs with hle
  · obtain ⟨hxs, hys⟩ := hle_iff.mp hle
    have hsub_eq : bidegMon a b - bidegMon (x * s) (y * s) = bidegMon (a - x * s) (b - y * s) := by
      ext i
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        simp [bidegMon_apply_zero, bidegMon_apply_one]
    have hG_coeff : ∀ u v : ℕ, G.coeff (bidegMon u v) = (g (u, v) : ℚ) := fun u v ↦ by
      simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        coeff_X_zero_pow_mul_X_one_pow]
      by_cases huv : u ≤ B ∧ v ≤ B
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro v' _ hv'; simp [hv']
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hu']
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hgz : g (u, v) = 0 := by
          have hbz : bidegDim q (u, v) = 0 := by
            by_contra hne; have := hB (u, v) hne; omega
          exact Nat.eq_zero_of_le_zero (hbz ▸ hg_le (u, v))
        rw [hgz, Nat.cast_zero]
        refine Finset.sum_eq_zero fun u' hu' ↦ Finset.sum_eq_zero fun v' hv' ↦ ?_
        have hu'l := Finset.mem_range.mp hu'
        have hv'l := Finset.mem_range.mp hv'
        have hne : ¬ (u' = u ∧ v' = v) := by omega
        simp [hne]
    rw [hsub_eq, hG_coeff]
    have h1 : (a : ℤ) - (s : ℤ) * (x : ℤ) = ((a - x * s : ℕ) : ℤ) := by
      have : s * x = x * s := mul_comm _ _; omega
    have h2 : (b : ℤ) - (s : ℤ) * (y : ℤ) = ((b - y * s : ℕ) : ℤ) := by
      have : s * y = y * s := mul_comm _ _; omega
    rw [h1, h2]
  · have hnot : ¬ (x * s ≤ a ∧ y * s ≤ b) := fun hh ↦ hle (hle_iff.mpr hh)
    have hgz : g ((a : ℤ) - (s : ℤ) * x, (b : ℤ) - (s : ℤ) * y) = 0 := by
      have hbz : bidegDim q ((a : ℤ) - (s : ℤ) * x, (b : ℤ) - (s : ℤ) * y) = 0 := by
        apply bidegDim_eq_zero_of_neg
        have hxcomm : (s : ℤ) * x = (x * s : ℕ) := by push_cast; ring
        have hycomm : (s : ℤ) * y = (y * s : ℕ) := by push_cast; ring
        omega
      exact Nat.eq_zero_of_le_zero (hbz ▸ hg_le _)
    rw [hgz, Nat.cast_zero]

end AxisAndHilbert

/-! ### 4. Alternating reflection chain, Hilbert factorization, and `(2, 2)` bound `≤ 5` -/

private structure ReflState (K : Type*) [Field K] where
  mat : Matrix (Fin 2) (Fin 2) Kˣ
  fin : Module.Finite K (NicholsAlgebra (valMatrix mat))

section ReflChain

variable {K : Type*} [Field K]

private noncomputable def reflStep0 (st : ReflState K) : ReflState K :=
  ⟨reflectBraiding 0
      (fun i : Fin 2 ↦ if i = 0 then 2 else -(rootStringLen (valMatrix st.mat) 0 1 : ℤ)) st.mat,
    @finite_nicholsAlgebra_reflectBraiding_zero K _ st.mat st.fin⟩

private noncomputable def reflStep1 (st : ReflState K) : ReflState K :=
  ⟨reflectBraiding 1
      (fun i : Fin 2 ↦ if i = 1 then 2 else -(rootStringLen (valMatrix st.mat) 1 0 : ℤ)) st.mat,
    @finite_nicholsAlgebra_reflectBraiding_one K _ st.mat st.fin⟩

private noncomputable def reflChain (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] : ℕ → ReflState K
  | 0 => ⟨q, inferInstance⟩
  | k + 1 => if Even k then reflStep0 (reflChain q k) else reflStep1 (reflChain q k)

private noncomputable def stepOrder (st : ReflState K) (k : ℕ) : ℕ :=
  if Even k then
    (WithTop.ne_top_iff_exists.mp
      (ne_of_lt (@quantumTruncOrder_zero_lt_top_of_finite K _ (valMatrix st.mat) st.fin))).choose
  else
    (WithTop.ne_top_iff_exists.mp
      (ne_of_lt (@quantumTruncOrder_one_lt_top_of_finite K _ (valMatrix st.mat) st.fin))).choose

private theorem stepOrder_spec_even (st : ReflState K) {k : ℕ} (hk : Even k) :
    quantumTruncOrder (valMatrix st.mat 0 0) = (stepOrder st k : ℕ∞) := by
  simp only [stepOrder, hk, ↓reduceIte]
  exact ((WithTop.ne_top_iff_exists.mp
    (ne_of_lt
      (@quantumTruncOrder_zero_lt_top_of_finite K _ (valMatrix st.mat) st.fin))).choose_spec).symm

private theorem stepOrder_spec_odd (st : ReflState K) {k : ℕ} (hk : ¬ Even k) :
    quantumTruncOrder (valMatrix st.mat 1 1) = (stepOrder st k : ℕ∞) := by
  simp only [stepOrder, hk, ↓reduceIte]
  exact ((WithTop.ne_top_iff_exists.mp
    (ne_of_lt
      (@quantumTruncOrder_one_lt_top_of_finite K _ (valMatrix st.mat) st.fin))).choose_spec).symm

private theorem two_le_stepOrder (st : ReflState K) (k : ℕ) : 2 ≤ stepOrder st k := by
  by_cases hk : Even k
  · exact two_le_of_quantumTruncOrder_eq_coe (stepOrder_spec_even st hk)
  · exact two_le_of_quantumTruncOrder_eq_coe (stepOrder_spec_odd st hk)

private noncomputable def stepCartan (st : ReflState K) (k : ℕ) : ℕ :=
  if Even k then rootStringLen (valMatrix st.mat) 0 1 else rootStringLen (valMatrix st.mat) 1 0

private noncomputable def rootPair (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, -1), (1, 0))
  | k + 1 =>
    let p := rootPair q k
    let c : ℤ := stepCartan (reflChain q k) k
    (p.2, (c * p.2.1 - p.1.1, c * p.2.2 - p.1.2))

private noncomputable def rootShift (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 =>
    let t := rootShift q k
    let r := (rootPair q k).2
    let n : ℤ := ((stepOrder (reflChain q k) k - 1 : ℕ) : ℤ)
    (t.1 + n * r.1, t.2 + n * r.2)

private noncomputable def rootAffine (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (k : ℕ) (u v : ℤ) : ℤ × ℤ :=
  let t := rootShift q k
  let rp := (rootPair q k).1
  let rc := (rootPair q k).2
  if Even k then (t.1 + u * rc.1 - v * rp.1, t.2 + u * rc.2 - v * rp.2)
  else (t.1 - u * rp.1 + v * rc.1, t.2 - u * rp.2 + v * rc.2)

private theorem rootPair_det (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (k : ℕ) :
    (rootPair q k).1.1 * (rootPair q k).2.2 - (rootPair q k).1.2 * (rootPair q k).2.1 = 1 := by
  induction k with
  | zero => simp [rootPair]
  | succ k ih =>
    simp only [rootPair]
    rw [← ih]; ring

private theorem bidegDim_reflChain (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (k : ℕ) (u v : ℤ) :
    bidegDim (reflChain q k).mat (u, v) = bidegDim q (rootAffine q k u v) := by
  induction k generalizing u v with
  | zero =>
    simp [reflChain, rootAffine, rootShift, rootPair]
  | succ k ih =>
    have hev_iff : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := fun h ↦ (hev_iff.mp h) hk
      have hstep : (reflChain q (k + 1)).mat = (reflStep0 (reflChain q k)).mat := by
        simp [reflChain, hk]
      rw [hstep]
      have hrefl := @bidegDim_reflect_zero K _ (reflChain q k).mat
        (stepOrder (reflChain q k) k) (stepOrder_spec_even (reflChain q k) hk)
        (reflChain q k).fin u v
      change bidegDim (reflStep0 (reflChain q k)).mat (u, v) = _
      rw [reflStep0, hrefl, ih]
      congr 1
      simp only [rootAffine, hk, hk1, ↓reduceIte, rootShift, rootPair, stepCartan]
      ext <;> ring
    · have hk1 : Even (k + 1) := hev_iff.mpr hk
      have hstep : (reflChain q (k + 1)).mat = (reflStep1 (reflChain q k)).mat := by
        simp [reflChain, hk]
      rw [hstep]
      have hrefl := @bidegDim_reflect_one K _ (reflChain q k).mat
        (stepOrder (reflChain q k) k) (stepOrder_spec_odd (reflChain q k) hk)
        (reflChain q k).fin u v
      change bidegDim (reflStep1 (reflChain q k)).mat (u, v) = _
      rw [reflStep1, hrefl, ih]
      congr 1
      simp only [rootAffine, hk, hk1, ↓reduceIte, rootShift, rootPair, stepCartan]
      ext <;> ring

private theorem rootAffine_inv (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] (k : ℕ) :
    ∃ ψ : ℤ × ℤ → ℤ × ℤ,
      (∀ d : ℤ × ℤ, rootAffine q k (ψ d).1 (ψ d).2 = d) ∧
      (∀ d : ℤ × ℤ, ∀ s : ℤ,
        (Even k → ψ (d.1 - s * (rootPair q k).2.1, d.2 - s * (rootPair q k).2.2) =
          ((ψ d).1 - s, (ψ d).2)) ∧
        (¬ Even k → ψ (d.1 - s * (rootPair q k).2.1, d.2 - s * (rootPair q k).2.2) =
          ((ψ d).1, (ψ d).2 - s))) := by
  let t := rootShift q k
  let rp := (rootPair q k).1
  let rc := (rootPair q k).2
  have hdet : rp.1 * rc.2 - rp.2 * rc.1 = 1 := rootPair_det q k
  let ψ : ℤ × ℤ → ℤ × ℤ := fun d ↦
    if Even k then
      (-(rp.2 * (d.1 - t.1) - rp.1 * (d.2 - t.2)), -(rc.2 * (d.1 - t.1) - rc.1 * (d.2 - t.2)))
    else
      (-(rc.2 * (d.1 - t.1) - rc.1 * (d.2 - t.2)), -(rp.2 * (d.1 - t.1) - rp.1 * (d.2 - t.2)))
  refine ⟨ψ, fun d ↦ ?_, fun d s ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
  · by_cases hk : Even k <;>
    · simp only [rootAffine, ψ, hk, ↓reduceIte]
      dsimp only [t, rp, rc] at hdet ⊢
      ext
      · calc _ = (rootShift q k).1 + (d.1 - (rootShift q k).1) *
              ((rootPair q k).1.1 * (rootPair q k).2.2 -
                (rootPair q k).1.2 * (rootPair q k).2.1) := by ring
          _ = d.1 := by rw [hdet]; ring
      · calc _ = (rootShift q k).2 + (d.2 - (rootShift q k).2) *
              ((rootPair q k).1.1 * (rootPair q k).2.2 -
                (rootPair q k).1.2 * (rootPair q k).2.1) := by ring
          _ = d.2 := by rw [hdet]; ring
  · simp only [ψ, hk, ↓reduceIte]
    dsimp only [t, rp, rc] at hdet ⊢
    ext
    · calc _ = -((rootPair q k).1.2 * (d.1 - (rootShift q k).1) -
            (rootPair q k).1.1 * (d.2 - (rootShift q k).2)) -
            s * ((rootPair q k).1.1 * (rootPair q k).2.2 -
              (rootPair q k).1.2 * (rootPair q k).2.1) := by ring
        _ = _ := by rw [hdet]; ring
    · ring
  · simp only [ψ, hk, ↓reduceIte]
    dsimp only [t, rp, rc] at hdet ⊢
    ext
    · ring
    · calc _ = -((rootPair q k).1.2 * (d.1 - (rootShift q k).1) -
            (rootPair q k).1.1 * (d.2 - (rootShift q k).2)) -
            s * ((rootPair q k).1.1 * (rootPair q k).2.2 -
              (rootPair q k).1.2 * (rootPair q k).2.1) := by ring
        _ = _ := by rw [hdet]; ring

/-- Universal bidegree-`(2, 2)` dimension bound for every finite-dimensional rank-`2` diagonal
Nichols algebra over a field `K`. -/
theorem finrank_nicholsBidegSubmodule_two_two_le_five (q : Matrix (Fin 2) (Fin 2) Kˣ)
    [Module.Finite K (NicholsAlgebra (valMatrix q))] :
    Module.finrank K (nicholsBidegSubmodule (valMatrix q) (2, 2)) ≤ 5 := by
  obtain ⟨B, hB⟩ := exists_bidegDim_bound q
  have hroot0 : (rootPair q 0).2 = (1, 0) := rfl
  have hroot1 : (rootPair q 1).2 = ((stepCartan (reflChain q 0) 0 : ℤ), 1) := by
    simp [rootPair]
  have hpos_all_le : ∀ k : ℕ, (∀ j ≤ k, 0 ≤ (rootPair q j).2.1 ∧ 0 ≤ (rootPair q j).2.2) →
      (k : ℤ) ≤ (rootShift q k).1 + (rootShift q k).2 := by
    intro k
    induction k with
    | zero => intro _; simp [rootShift]
    | succ k ih =>
      intro hall
      have ih' := ih fun j hj ↦ hall j (by omega)
      have hdet := rootPair_det q k
      have hk_nn := hall k (by omega)
      have hsum_pos : 1 ≤ (rootPair q k).2.1 + (rootPair q k).2.2 := by
        by_contra h0
        have h1 : (rootPair q k).2.1 = 0 := by omega
        have h2 : (rootPair q k).2.2 = 0 := by omega
        rw [h1, h2] at hdet; norm_num at hdet
      have hNge : (1 : ℤ) ≤ ((stepOrder (reflChain q k) k - 1 : ℕ) : ℤ) := by
        have := two_le_stepOrder (reflChain q k) k; omega
      simp only [rootShift]
      push_cast
      nlinarith
  have hshift_in_B : ∀ k : ℕ, (rootShift q k).1 + (rootShift q k).2 ≤ (B : ℤ) := fun k ↦ by
    have h00 : bidegDim q (rootShift q k) ≠ 0 := by
      have heq := bidegDim_reflChain q k 0 0
      have haff : rootAffine q k 0 0 = rootShift q k := by
        by_cases hk : Even k <;> simp [rootAffine, hk]
      rw [haff] at heq
      rw [← heq, ← Int.natCast_zero, bidegDim_nat]
      have hN0 := two_le_stepOrder (reflChain q k) 0
      rw [finrank_nicholsBidegSubmodule_zero_right (valMatrix (reflChain q k).mat)
        (stepOrder_spec_even (reflChain q k) ⟨0, rfl⟩) 0]
      simp [show 0 < stepOrder (reflChain q k) 0 by omega]
    exact (hB _ h00).2.2
  have hex_neg : ∃ k : ℕ, ¬ (0 ≤ (rootPair q k).2.1 ∧ 0 ≤ (rootPair q k).2.2) := by
    by_contra hall
    have hnn : ∀ j ≤ B + 1, 0 ≤ (rootPair q j).2.1 ∧ 0 ≤ (rootPair q j).2.2 := fun j _ ↦ by
      by_contra hnot; exact hall ⟨j, hnot⟩
    have h1 := hpos_all_le (B + 1) hnn
    have h2 := hshift_in_B (B + 1)
    omega
  classical
  let Kneg := Nat.find hex_neg
  have hKneg_spec : ¬ (0 ≤ (rootPair q Kneg).2.1 ∧ 0 ≤ (rootPair q Kneg).2.2) :=
    Nat.find_spec hex_neg
  have hKneg_ge2 : 2 ≤ Kneg := by
    by_contra hlt
    have hk01 : Kneg = 0 ∨ Kneg = 1 := by omega
    rcases hk01 with h0 | h1
    · rw [h0, hroot0] at hKneg_spec; exact hKneg_spec ⟨by omega, by omega⟩
    · rw [h1, hroot1] at hKneg_spec; exact hKneg_spec ⟨by omega, by omega⟩
  set L := Kneg - 1
  have hL_ge1 : 1 ≤ L := by omega
  have hL_succ : L + 1 = Kneg := by omega
  have hnn_leL : ∀ j ≤ L, 0 ≤ (rootPair q j).2.1 ∧ 0 ≤ (rootPair q j).2.2 := fun j hj ↦ by
    by_contra hnot
    exact Nat.find_min hex_neg (show j < Kneg by omega) hnot
  have hslope_step : ∀ j ≤ L,
      0 < (rootPair q j).2.1 * (rootPair q (j + 1)).2.2 -
        (rootPair q j).2.2 * (rootPair q (j + 1)).2.1 := fun j _ ↦ by
    have hdet := rootPair_det q (j + 1)
    have hprev : (rootPair q (j + 1)).1 = (rootPair q j).2 := rfl
    rw [hprev] at hdet; omega
  have hpos_x_ltL : ∀ j < L, 0 < (rootPair q j).2.1 := fun j hj ↦ by
    by_contra hle
    have hx0 : (rootPair q j).2.1 = 0 := by have := (hnn_leL j (by omega)).1; omega
    have hdet := rootPair_det q (j + 1)
    have hprev : (rootPair q (j + 1)).1 = (rootPair q j).2 := rfl
    rw [hprev, hx0, zero_mul, zero_sub] at hdet
    have hyj := (hnn_leL j (by omega)).2
    have hxj1 := (hnn_leL (j + 1) (by omega)).1
    nlinarith
  have hslope_lt : ∀ j k, j < k → k ≤ L →
      (rootPair q j).2.2 * (rootPair q k).2.1 < (rootPair q j).2.1 * (rootPair q k).2.2 := by
    intro j k hjk hkL
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
      · have := hslope_step j (by omega); omega
      · have ih' := ih hlt (by omega)
        have hstep := hslope_step k (by omega)
        have hxk_pos : 0 < (rootPair q k).2.1 := hpos_x_ltL k (by omega)
        have hmul : (rootPair q k).2.1 *
            ((rootPair q j).2.1 * (rootPair q (k + 1)).2.2 -
              (rootPair q j).2.2 * (rootPair q (k + 1)).2.1) =
            (rootPair q (k + 1)).2.1 *
              ((rootPair q j).2.1 * (rootPair q k).2.2 -
                (rootPair q j).2.2 * (rootPair q k).2.1) +
            (rootPair q j).2.1 *
              ((rootPair q k).2.1 * (rootPair q (k + 1)).2.2 -
                (rootPair q k).2.2 * (rootPair q (k + 1)).2.1) := by ring
        have hxj_pos := hpos_x_ltL j (by omega)
        have hxk1_nn := (hnn_leL (k + 1) hkL).1
        nlinarith
  let N : ℕ → ℕ := fun k ↦ stepOrder (reflChain q k) k
  have hN_ge2 : ∀ k, 2 ≤ N k := fun k ↦ two_le_stepOrder (reflChain q k) k
  let x : ℕ → ℕ := fun k ↦ (rootPair q k).2.1.toNat
  let y : ℕ → ℕ := fun k ↦ (rootPair q k).2.2.toNat
  have hx_cast : ∀ k ≤ L, (x k : ℤ) = (rootPair q k).2.1 := fun k hk ↦
    Int.toNat_of_nonneg (hnn_leL k hk).1
  have hy_cast : ∀ k ≤ L, (y k : ℤ) = (rootPair q k).2.2 := fun k hk ↦
    Int.toNat_of_nonneg (hnn_leL k hk).2
  have hxy_ne : ∀ k ≤ L, x k ≠ 0 ∨ y k ≠ 0 := fun k hk ↦ by
    have hdet := rootPair_det q k
    by_contra h0; push Not at h0
    have h1 : (rootPair q k).2.1 = 0 := by rw [← hx_cast k hk, h0.1]; rfl
    have h2 : (rootPair q k).2.2 = 0 := by rw [← hy_cast k hk, h0.2]; rfl
    rw [h1, h2] at hdet; norm_num at hdet
  have hcop : ∀ k < L + 1, Nat.Coprime (x k) (y k) := fun k hk ↦ by
    have hkL : k ≤ L := by omega
    have hdet := rootPair_det q k
    rw [← hx_cast k hkL, ← hy_cast k hkL] at hdet
    have hdvd : ((Nat.gcd (x k) (y k) : ℕ) : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    exact Int.natCast_dvd_natCast.mp hdvd |> Nat.eq_one_of_dvd_one
  have hdvd_each : ∀ k ∈ Finset.range (L + 1), qPoly (N k) (x k) (y k) ∣ hilbertPoly q B := by
    intro k hk
    have hkL : k ≤ L := by have := Finset.mem_range.mp hk; omega
    obtain ⟨ψ, hψ_inv, hψ_shift⟩ := rootAffine_inv q k
    have hNge : 1 ≤ N k := by have := hN_ge2 k; omega
    by_cases hev : Even k
    · obtain ⟨a, ha⟩ := @bidegDim_decomp_zero K _ (reflChain q k).mat (N k)
        (stepOrder_spec_even (reflChain q k) hev) (reflChain q k).fin
      refine qPoly_dvd_hilbertPoly hB hNge (fun d ↦ a (ψ d)) fun d ↦ ?_
      have h1 : bidegDim q d = bidegDim (reflChain q k).mat (ψ d) := by
        rw [bidegDim_reflChain, hψ_inv]
      rw [h1, ha]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := (hψ_shift d s).1 hev
      rw [← hx_cast k hkL, ← hy_cast k hkL] at hs
      rw [hs]
    · obtain ⟨a, ha⟩ := @bidegDim_decomp_one K _ (reflChain q k).mat (N k)
        (stepOrder_spec_odd (reflChain q k) hev) (reflChain q k).fin
      refine qPoly_dvd_hilbertPoly hB hNge (fun d ↦ a (ψ d)) fun d ↦ ?_
      have h1 : bidegDim q d = bidegDim (reflChain q k).mat (ψ d) := by
        rw [bidegDim_reflChain, hψ_inv]
      rw [h1, ha]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := (hψ_shift d s).2 hev
      rw [← hx_cast k hkL, ← hy_cast k hkL] at hs
      rw [hs]
  have hrel : (Finset.range (L + 1) : Set ℕ).Pairwise
      (fun j k ↦ IsRelPrime (qPoly (N j) (x j) (y j)) (qPoly (N k) (x k) (y k))) := by
    intro j hj k hk hne
    have hjL : j ≤ L := by have := Finset.mem_range.mp hj; omega
    have hkL : k ≤ L := by have := Finset.mem_range.mp hk; omega
    have hdet_ne : x j * y k ≠ y j * x k := by
      intro heq
      have hcast : (x j : ℤ) * (y k : ℤ) = (y j : ℤ) * (x k : ℤ) := by exact_mod_cast heq
      rw [hx_cast j hjL, hy_cast j hjL, hx_cast k hkL, hy_cast k hkL] at hcast
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hslope_lt j k hlt hkL; linarith
      · have := hslope_lt k j hgt hjL; linarith
    exact isRelPrime_qPoly
      (by have := hN_ge2 j; omega)
      (by have := hN_ge2 k; omega) hdet_ne
  let P : MvPolynomial (Fin 2) ℚ := ∏ k ∈ Finset.range (L + 1), qPoly (N k) (x k) (y k)
  have hPdvd : P ∣ hilbertPoly q B := Finset.prod_dvd_of_isRelPrime hrel hdvd_each
  obtain ⟨Q, hHQ⟩ := hPdvd
  have hshift_eq : ∀ m ≤ L + 1,
      (rootShift q m).1 = ((∑ k ∈ Finset.range m, x k * (N k - 1) : ℕ) : ℤ) ∧
      (rootShift q m).2 = ((∑ k ∈ Finset.range m, y k * (N k - 1) : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero => intro _; simp [rootShift]
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [rootShift, Nat.cast_add, Nat.cast_mul, ih1, ih2, hx_cast m (by omega),
        hy_cast m (by omega), N]
      exact ⟨by ring, by ring⟩
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk ↦
    qPoly_ne_zero (by have := hN_ge2 k; omega)
      (hxy_ne k (by have := Finset.mem_range.mp hk; omega))
  have hH_eval0 : MvPolynomial.eval 0 (hilbertPoly q B) = 1 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← bidegMon_zero_zero,
      coeff_hilbertPoly hB 0 0, bidegDim_nat]
    have h0 := two_le_stepOrder (reflChain q 0) 0
    rw [finrank_nicholsBidegSubmodule_zero_right (valMatrix q)
      (stepOrder_spec_even (reflChain q 0) ⟨0, rfl⟩) 0]
    simp [show 0 < stepOrder (reflChain q 0) 0 by omega]
  have hP_eval0 : MvPolynomial.eval 0 P = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun k hk ↦
      eval_zero_qPoly (by have := hN_ge2 k; omega)
        (hxy_ne k (by have := Finset.mem_range.mp hk; omega))
  have hQ_eval0 : MvPolynomial.eval 0 Q = 1 := by
    have := congrArg (MvPolynomial.eval 0) hHQ
    rw [map_mul, hH_eval0, hP_eval0, one_mul] at this
    exact this.symm
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hQ_eval0; exact zero_ne_one hQ_eval0
  have hP_deg0 : P.degreeOf 0 = ∑ k ∈ Finset.range (L + 1), x k * (N k - 1) := by
    rw [MvPolynomial.degreeOf_prod_eq _ _ (fun k hk ↦
      qPoly_ne_zero (by have := hN_ge2 k; omega)
        (hxy_ne k (by have := Finset.mem_range.mp hk; omega)))]
    exact Finset.sum_congr rfl fun k hk ↦
      degreeOf_zero_qPoly (by have := hN_ge2 k; omega)
        (hxy_ne k (by have := Finset.mem_range.mp hk; omega))
  have hP_deg1 : P.degreeOf 1 = ∑ k ∈ Finset.range (L + 1), y k * (N k - 1) := by
    rw [MvPolynomial.degreeOf_prod_eq _ _ (fun k hk ↦
      qPoly_ne_zero (by have := hN_ge2 k; omega)
        (hxy_ne k (by have := Finset.mem_range.mp hk; omega)))]
    exact Finset.sum_congr rfl fun k hk ↦
      degreeOf_one_qPoly (by have := hN_ge2 k; omega)
        (hxy_ne k (by have := Finset.mem_range.mp hk; omega))
  have hQ_eq_one : Q = 1 := by
    by_cases hxL : (rootPair q L).2.1 = 0
    · have hdetL := rootPair_det q L
      rw [hxL, mul_zero, sub_zero] at hdetL
      have hyL : (rootPair q L).2.2 = 1 := by
        have hy_nn := (hnn_leL L le_rfl).2
        have hprev_nn : 0 ≤ (rootPair q L).1.1 := by
          have : (rootPair q L).1 = (rootPair q (L - 1)).2 := by
            have hL1 : L - 1 + 1 = L := by omega
            rw [← hL1]; rfl
          rw [this]; exact (hnn_leL (L - 1) (by omega)).1
        have hprev_pos : 1 ≤ (rootPair q L).1.1 := by
          by_contra h0
          have : (rootPair q L).1.1 = 0 := by omega
          rw [this, zero_mul] at hdetL; omega
        have hy_pos : 1 ≤ (rootPair q L).2.2 := by
          by_contra h0
          have : (rootPair q L).2.2 = 0 := by omega
          rw [this, mul_zero] at hdetL; omega
        by_contra hne
        have : 2 ≤ (rootPair q L).2.2 := by omega
        nlinarith
      have hprev1 : (rootPair q L).1.1 = 1 := by rw [hyL, mul_one] at hdetL; exact hdetL
      have hxL0 : x L = 0 := by have := hx_cast L le_rfl; omega
      have hyL1 : y L = 1 := by have := hy_cast L le_rfl; omega
      set D0 := ∑ k ∈ Finset.range L, x k * (N k - 1)
      have hP_deg0' : P.degreeOf 0 = D0 := by
        rw [hP_deg0, Finset.sum_range_succ, hxL0, zero_mul, add_zero]
      have htL1 : (rootShift q L).1 = (D0 : ℤ) := (hshift_eq L (by omega)).1
      set T2 := ∑ k ∈ Finset.range L, y k * (N k - 1)
      have htL2 : (rootShift q L).2 = (T2 : ℤ) := (hshift_eq L (by omega)).2
      obtain ⟨ψ, hψ_inv, _⟩ := rootAffine_inv q L
      have hH_deg0 : (hilbertPoly q B).degreeOf 0 ≤ D0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        rw [MvPolynomial.mem_support_iff, eq_bidegMon m, coeff_hilbertPoly hB] at hm
        have hnz : bidegDim q (m 0, m 1) ≠ 0 := by exact_mod_cast hm
        have hnzL : bidegDim (reflChain q L).mat (ψ (m 0, m 1)) ≠ 0 := by
          rw [bidegDim_reflChain, hψ_inv]; exact hnz
        have hψ_nn : 0 ≤ (ψ (m 0, m 1)).1 ∧ 0 ≤ (ψ (m 0, m 1)).2 := by
          by_contra hnot; exact hnzL (by simp [bidegDim, hnot])
        have haff := congrArg Prod.fst (hψ_inv (m 0, m 1))
        by_cases hev : Even L <;>
          simp only [rootAffine, hev, ↓reduceIte, hxL, hprev1, htL1] at haff <;> omega
      have hQ_deg0 : Q.degreeOf 0 = 0 := by
        have := congrArg (MvPolynomial.degreeOf 0) hHQ
        rw [MvPolynomial.degreeOf_mul_eq hP_ne hQ_ne, hP_deg0'] at this
        omega
      let E := MvPolynomial.finSuccEquiv ℚ 1
      have hEQ_deg : (E Q).natDegree = 0 := by
        rw [MvPolynomial.natDegree_finSuccEquiv, hQ_deg0]
      obtain ⟨q₁, hq₁⟩ : ∃ q₁ : MvPolynomial (Fin 1) ℚ, E Q = Polynomial.C q₁ :=
        ⟨(E Q).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hEQ_deg⟩
      have hE_eq := congrArg E hHQ
      rw [map_mul, hq₁] at hE_eq
      have hcoeff_eq := congrArg (fun f : Polynomial (MvPolynomial (Fin 1) ℚ) ↦ f.coeff D0) hE_eq
      rw [Polynomial.coeff_mul_C] at hcoeff_eq
      have hEP_lead : (E P).coeff D0 =
          MvPolynomial.X 0 ^ T2 * ∑ s ∈ Finset.range (N L), MvPolynomial.X 0 ^ s := by
        have hEP_deg : (E P).natDegree = D0 := by
          rw [MvPolynomial.natDegree_finSuccEquiv, hP_deg0']
        rw [← hEP_deg, ← Polynomial.leadingCoeff, show E P =
            ∏ k ∈ Finset.range (L + 1), E (qPoly (N k) (x k) (y k)) from map_prod E _ _,
          Polynomial.leadingCoeff_prod, Finset.prod_range_succ]
        have hprod_lt : (∏ k ∈ Finset.range L, (E (qPoly (N k) (x k) (y k))).leadingCoeff) =
            MvPolynomial.X 0 ^ T2 := by
          have hterm : ∀ k ∈ Finset.range L,
              (E (qPoly (N k) (x k) (y k))).leadingCoeff =
                MvPolynomial.X 0 ^ (y k * (N k - 1)) := fun k hk ↦ by
            have hkL : k < L := Finset.mem_range.mp hk
            have hx_pos : 0 < x k := by
              have := hpos_x_ltL k hkL
              have := hx_cast k (by omega)
              omega
            exact (finSuccEquiv_qPoly_leadingCoeff
              (by have := hN_ge2 k; omega) hx_pos).2
          rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
        have hlast : (E (qPoly (N L) (x L) (y L))).leadingCoeff =
            ∑ s ∈ Finset.range (N L), (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ s := by
          rw [hxL0, hyL1, finSuccEquiv_qPoly_zero_one, Polynomial.leadingCoeff_C]
        rw [hprod_lt, hlast]
      have hEH_lead : (E (hilbertPoly q B)).coeff D0 =
          MvPolynomial.X 0 ^ T2 * ∑ s ∈ Finset.range (N L), MvPolynomial.X 0 ^ s := by
        ext m
        have hm : m = Finsupp.single 0 (m 0) :=
          Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
        rw [hm, MvPolynomial.finSuccEquiv_coeff_coeff]
        have hcons : Finsupp.cons D0 (Finsupp.single (0 : Fin 1) (m 0)) = bidegMon D0 (m 0) := by
          ext i
          rcases fin2_eq_zero_or_one i with rfl | rfl
          · simp [bidegMon_apply_zero]
          · rw [bidegMon_apply_one, show (1 : Fin 2) = Fin.succ 0 from rfl, Finsupp.cons_succ,
              Finsupp.single_eq_same]
        rw [hcons, coeff_hilbertPoly hB]
        have hdim_eq : bidegDim q (D0, m 0) = if T2 ≤ m 0 ∧ m 0 < T2 + N L then 1 else 0 := by
          by_cases hev : Even L
          · have haff : rootAffine q L ((m 0 : ℤ) - (T2 : ℤ)) 0 = ((D0 : ℤ), (m 0 : ℤ)) := by
              simp only [rootAffine, hev, ↓reduceIte, hxL, hyL, htL1, htL2]
              ext <;> ring
            rw [← haff, ← bidegDim_reflChain]
            by_cases hge : T2 ≤ m 0
            · have hsub : (m 0 : ℤ) - (T2 : ℤ) = ((m 0 - T2 : ℕ) : ℤ) := by omega
              rw [hsub, ← Int.natCast_zero, bidegDim_nat,
                finrank_nicholsBidegSubmodule_zero_right (valMatrix (reflChain q L).mat)
                  (stepOrder_spec_even (reflChain q L) hev)]
              dsimp only [N]; split_ifs <;> omega
            · rw [bidegDim_eq_zero_of_neg _ (Or.inl (by omega))]
              simp [hge]
          · have haff : rootAffine q L 0 ((m 0 : ℤ) - (T2 : ℤ)) = ((D0 : ℤ), (m 0 : ℤ)) := by
              simp only [rootAffine, hev, ↓reduceIte, hxL, hyL, htL1, htL2]
              ext <;> ring
            rw [← haff, ← bidegDim_reflChain]
            by_cases hge : T2 ≤ m 0
            · have hsub : (m 0 : ℤ) - (T2 : ℤ) = ((m 0 - T2 : ℕ) : ℤ) := by omega
              rw [hsub, ← Int.natCast_zero, bidegDim_nat,
                finrank_nicholsBidegSubmodule_zero_left (valMatrix (reflChain q L).mat)
                  (stepOrder_spec_odd (reflChain q L) hev)]
              dsimp only [N]; split_ifs <;> omega
            · rw [bidegDim_eq_zero_of_neg _ (Or.inr (by omega))]
              simp [hge]
        rw [hdim_eq, Finset.mul_sum, MvPolynomial.coeff_sum]
        have hterm_eq : ∀ s ∈ Finset.range (N L),
            ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ T2 * MvPolynomial.X 0 ^ s).coeff
              (Finsupp.single 0 (m 0)) = if T2 + s = m 0 then 1 else 0 := fun s _ ↦ by
          rw [← pow_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          by_cases h : T2 + s = m 0
          · rw [h]; simp
          · have hne : Finsupp.single (0 : Fin 1) (T2 + s) ≠ Finsupp.single 0 (m 0) := fun heq ↦
              h (by simpa using congrFun (congrArg DFunLike.coe heq) 0)
            simp only [h, hne, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm_eq]
        split_ifs with hrange
        · rw [Finset.sum_eq_single (m 0 - T2)]
          · simp [show T2 + (m 0 - T2) = m 0 by omega]
          · intro s _ hsne; simp [show T2 + s ≠ m 0 by omega]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Nat.cast_zero]
          symm
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hsl := Finset.mem_range.mp hs
          simp [show T2 + s ≠ m 0 by omega]
      rw [hEH_lead, hEP_lead] at hcoeff_eq
      have hlead_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ T2 *
          ∑ s ∈ Finset.range (N L), MvPolynomial.X 0 ^ s ≠ 0 := by
        intro hz
        have hc := congrArg (fun f : MvPolynomial (Fin 1) ℚ ↦ f.coeff (Finsupp.single 0 T2)) hz
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finset.mul_sum, MvPolynomial.coeff_sum,
          Finset.sum_eq_single 0] at hc
        · rw [pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
          simp at hc
        · intro s _ hs0
          rw [← pow_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single (0 : Fin 1) (T2 + s) ≠ Finsupp.single 0 T2 := fun heq ↦
            hs0 (by
              have : T2 + s = T2 := by simpa using congrFun (congrArg DFunLike.coe heq) 0
              omega)
          simp only [hne, ↓reduceIte]
        · intro hnot
          have hN := hN_ge2 L
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hq1_eq : q₁ = 1 :=
        mul_left_cancel₀ hlead_ne (hcoeff_eq.symm.trans (mul_one _).symm)
      apply E.injective
      rw [hq₁, hq1_eq, map_one, map_one]
    · have hxL_pos : 0 < (rootPair q L).2.1 := by have := (hnn_leL L le_rfl).1; omega
      have hyL_pos : 0 < (rootPair q L).2.2 := by
        have h0L := hslope_lt 0 L (by omega) le_rfl
        rw [hroot0] at h0L; omega
      have hdet_next := rootPair_det q (L + 1)
      have hprev_next : (rootPair q (L + 1)).1 = (rootPair q L).2 := rfl
      rw [hprev_next] at hdet_next
      rw [← hL_succ] at hKneg_spec
      have hnext_neg : (rootPair q (L + 1)).2.1 < 0 ∧ (rootPair q (L + 1)).2.2 ≤ 0 := by
        have hcases : (rootPair q (L + 1)).2.1 < 0 ∨ (rootPair q (L + 1)).2.2 < 0 := by omega
        rcases hcases with hx' | hy'
        · refine ⟨hx', ?_⟩
          by_contra hgt
          have hy'1 : 1 ≤ (rootPair q (L + 1)).2.2 := by omega
          nlinarith
        · refine ⟨?_, by omega⟩
          by_contra hge
          nlinarith
      obtain ⟨ψ, hψ_inv, _⟩ := rootAffine_inv q (L + 1)
      have ht_eq := hshift_eq (L + 1) le_rfl
      have hψ_nn_of_supp : ∀ m ∈ (hilbertPoly q B).support,
          0 ≤ (ψ (m 0, m 1)).1 ∧ 0 ≤ (ψ (m 0, m 1)).2 := fun m hm ↦ by
        rw [MvPolynomial.mem_support_iff, eq_bidegMon m, coeff_hilbertPoly hB] at hm
        have hnz : bidegDim q (m 0, m 1) ≠ 0 := by exact_mod_cast hm
        have hnz' : bidegDim (reflChain q (L + 1)).mat (ψ (m 0, m 1)) ≠ 0 := by
          rw [bidegDim_reflChain, hψ_inv]; exact hnz
        by_contra hnot; exact hnz' (by simp [bidegDim, hnot])
      have hH_deg0 : (hilbertPoly q B).degreeOf 0 ≤ P.degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup, hP_deg0]
        refine Finset.sup_le fun m hm ↦ ?_
        have hψ_nn := hψ_nn_of_supp m hm
        have haff := congrArg Prod.fst (hψ_inv (m 0, m 1))
        suffices (m 0 : ℤ) ≤ ((∑ k ∈ Finset.range (L + 1), x k * (N k - 1) : ℕ) : ℤ) by
          exact_mod_cast this
        by_cases hev : Even (L + 1) <;>
          simp only [rootAffine, hev, ↓reduceIte, hprev_next, ht_eq.1] at haff <;> nlinarith
      have hH_deg1 : (hilbertPoly q B).degreeOf 1 ≤ P.degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup, hP_deg1]
        refine Finset.sup_le fun m hm ↦ ?_
        have hψ_nn := hψ_nn_of_supp m hm
        have haff := congrArg Prod.snd (hψ_inv (m 0, m 1))
        suffices (m 1 : ℤ) ≤ ((∑ k ∈ Finset.range (L + 1), y k * (N k - 1) : ℕ) : ℤ) by
          exact_mod_cast this
        by_cases hev : Even (L + 1) <;>
          simp only [rootAffine, hev, ↓reduceIte, hprev_next, ht_eq.2] at haff <;> nlinarith
      have hQ_deg0 : Q.degreeOf 0 = 0 := by
        have := congrArg (MvPolynomial.degreeOf 0) hHQ
        rw [MvPolynomial.degreeOf_mul_eq hP_ne hQ_ne] at this; omega
      have hQ_deg1 : Q.degreeOf 1 = 0 := by
        have := congrArg (MvPolynomial.degreeOf 1) hHQ
        rw [MvPolynomial.degreeOf_mul_eq hP_ne hQ_ne] at this; omega
      have hQtot : Q.totalDegree = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun d hd ↦ ?_
        have hd0 : d 0 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 0 hd).trans hQ_deg0.le)
        have hd1 : d 1 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 1 hd).trans hQ_deg1.le)
        have hdz : d = 0 := by
          ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hd0, hd1]
        simp [hdz]
      have hQC : Q = MvPolynomial.C (Q.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQtot
      rw [hQC, MvPolynomial.eval_C] at hQ_eval0
      rw [hQC, hQ_eval0, map_one]
  rw [hQ_eq_one, mul_one] at hHQ
  have hinj : ∀ j k, j < L + 1 → k < L + 1 → x j = x k → y j = y k → j = k := by
    intro j k hj hk hxe hye
    by_contra hne
    have hxj := hx_cast j (by omega)
    have hyj := hy_cast j (by omega)
    have hxk := hx_cast k (by omega)
    have hyk := hy_cast k (by omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hslope_lt j k hlt (by omega); nlinarith
    · have := hslope_lt k j hgt (by omega); nlinarith
  have hbound := coeff_two_two_prod_qPoly_le_five N x y hcop hinj
  change P.coeff (bidegMon 2 2) ≤ 5 at hbound
  rw [← hHQ, coeff_hilbertPoly hB 2 2, bidegDim_nat] at hbound
  exact_mod_cast hbound

end ReflChain

end NicholsAlgebra
