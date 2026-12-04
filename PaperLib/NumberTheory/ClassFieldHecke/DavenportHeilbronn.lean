module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.FundamentalDiscriminant

import PaperLib.NumberTheory.ClassFieldHecke.CubicCuspBound
import PaperLib.NumberTheory.ClassFieldHecke.CubicGeometryCount
import PaperLib.NumberTheory.ClassFieldHecke.CubicLocalDensity
import PaperLib.NumberTheory.ClassFieldHecke.CubicSieveTail
import PaperLib.NumberTheory.ClassFieldHecke.CubicTorsionAlgebra
import PaperLib.NumberTheory.SelbergDelange.Cofactor
import Mathlib.Data.ZMod.Basic

/-!
# Davenport–Heilbronn `3`-Torsion Average for Imaginary Quadratic Fields

Proves the Davenport–Heilbronn theorem (1971) on the average size of the `3`-torsion subgroup
`Cl(ℚ(√(-Δ)))[3]` over negative fundamental discriminants `-Δ ∈ (-N, 0)`:
1. **Euler product limits**: from `EulerProduct.hasProd_primes_one_sub_inv_sq`, the finite prime
   products `∏_{p ≤ Y} (1 - p⁻²)` and `∏_{3 ≤ p ≤ Y} (1 - p⁻²)` converge to `6 / π²` and `8 / π²`.
2. **Fundamental cubic density**: combining `CubicCuspBound.tendsto_symCubicLocalSet_div` with
   `CubicSieveTail.card_symCubicLocalSet_sdiff_fund_le` yields
   `#(symCubicFundSet N) / N → 3 / π²`.
3. **Negative fundamental discriminant density**: an elementary finite-prime sieve proves
   `F⁻(N) / N → 3 / π²`.
4. **Davenport–Heilbronn average**: partitioning `symCubicFundSet N` by `-Δ = -v.cubicDisc` and
   applying `CubicTorsionAlgebra.card_symCubic_pos_eq_classGroupThreeTorsion_sub_one` proves
   `(∑_{-Δ ∈ (-N, 0)} |Cl(ℚ(√(-Δ)))[3]|) / F⁻(N) → 2`.
-/

public section

open scoped BigOperators NumberField Topology

namespace TauCeti.DavenportHeilbronn

open Filter Finset TauCeti.CubicTorsionAlgebra TauCeti.CubicLocalDensity
open TauCeti.CubicGeometryCount TauCeti.CubicCuspBound TauCeti.CubicSieveTail
open BinaryQuadraticForm

/-! ### Part 1: Euler Product Limits -/

private def primeSubtypeUpTo (Y : ℕ) : Finset Nat.Primes :=
  (primesUpTo Y).attach.map
    ({ toFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
       inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h) } :
      {x : ℕ // x ∈ primesUpTo Y} ↪ Nat.Primes)

private theorem mem_primeSubtypeUpTo {Y : ℕ} {p : Nat.Primes} :
    p ∈ primeSubtypeUpTo Y ↔ (p : ℕ) ∈ primesUpTo Y := by
  rw [primeSubtypeUpTo, Finset.mem_map]
  refine ⟨?_, fun hp ↦ ⟨⟨(p : ℕ), hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  rintro ⟨⟨q, hq⟩, _, hEq⟩
  have : q = (p : ℕ) := congrArg Subtype.val hEq
  rwa [← this]

private theorem tendsto_primeSubtypeUpTo : Tendsto primeSubtypeUpTo atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun p : Nat.Primes ↦ (p : ℕ)), fun Y hY p hp ↦ ?_⟩
  rw [mem_primeSubtypeUpTo]
  change (p : ℕ) ∈ (Finset.Icc 2 Y).filter Nat.Prime
  rw [Finset.mem_filter, Finset.mem_Icc]
  have hle : (p : ℕ) ≤ s.sup (fun q : Nat.Primes ↦ (q : ℕ)) :=
    Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp
  exact ⟨⟨p.2.two_le, hle.trans hY⟩, p.2⟩

private theorem tendsto_prod_primesUpTo_one_sub_inv_sq :
    Tendsto (fun Y : ℕ ↦ ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2))
      atTop (nhds (6 / Real.pi ^ 2)) := by
  have hC : Tendsto (fun Y : ℕ ↦ ∏ p ∈ primeSubtypeUpTo Y, (1 - 1 / (p : ℂ) ^ 2))
      atTop (nhds (6 / (Real.pi : ℂ) ^ 2)) :=
    EulerProduct.hasProd_primes_one_sub_inv_sq.comp tendsto_primeSubtypeUpTo
  have hre := (Complex.continuous_re.continuousAt.tendsto).comp hC
  have hlim : (6 / (Real.pi : ℂ) ^ 2).re = 6 / Real.pi ^ 2 := by
    have h1 : ((6 / Real.pi ^ 2 : ℝ) : ℂ) = 6 / (Real.pi : ℂ) ^ 2 := by push_cast; rfl
    rw [← h1, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun Y ↦ ?_
  dsimp only [Function.comp_apply]
  have hbij : ∏ p ∈ primeSubtypeUpTo Y, (1 - 1 / (p : ℂ) ^ 2) =
      ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℂ) ^ 2) := by
    refine Finset.prod_bij (fun (p : Nat.Primes) _ ↦ (p : ℕ))
      (fun p hp ↦ mem_primeSubtypeUpTo.mp hp)
      (fun p₁ _ p₂ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, mem_primeSubtypeUpTo.mpr hp, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcast : ((∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) : ℝ) : ℂ) =
      ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℂ) ^ 2) := by
    push_cast; rfl
  rw [hbij, ← hcast, Complex.ofReal_re]

private theorem tendsto_prod_primesUpTo_sq :
    Tendsto (fun Y : ℕ ↦ ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2)
      atTop (nhds (36 / Real.pi ^ 4)) := by
  have hsq := tendsto_prod_primesUpTo_one_sub_inv_sq.pow 2
  have hlim : (6 / Real.pi ^ 2) ^ 2 = 36 / Real.pi ^ 4 := by ring
  rw [hlim] at hsq
  exact hsq.congr fun Y ↦ (Finset.prod_pow _ _ _).symm

private theorem tendsto_prod_oddPrimesUpTo :
    Tendsto (fun Y : ℕ ↦ ∏ p ∈ oddPrimesUpTo Y, (1 - 1 / (p : ℝ) ^ 2))
      atTop (nhds (8 / Real.pi ^ 2)) := by
  have hmul := tendsto_prod_primesUpTo_one_sub_inv_sq.const_mul ((4 : ℝ) / 3)
  have hlim : (4 : ℝ) / 3 * (6 / Real.pi ^ 2) = 8 / Real.pi ^ 2 := by ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with Y hY
  have hins : primesUpTo Y = insert 2 (oddPrimesUpTo Y) := by
    ext p
    rw [Finset.mem_insert]
    change p ∈ (Finset.Icc 2 Y).filter Nat.Prime ↔ p = 2 ∨ p ∈ (Finset.Icc 3 Y).filter Nat.Prime
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hY'⟩, hp⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨⟨by omega, hY'⟩, hp⟩
    · rintro (rfl | ⟨⟨h3, hY'⟩, hp⟩)
      · exact ⟨⟨le_rfl, hY⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hY'⟩, hp⟩
  have hnot2 : 2 ∉ oddPrimesUpTo Y := by
    change 2 ∉ (Finset.Icc 3 Y).filter Nat.Prime
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hins, Finset.prod_insert hnot2]
  norm_num
  ring

/-! ### Part 2: Density of Fundamental Symmetric Binary Cubic Forms -/

private theorem tendsto_symCubicFundSet_div :
    Tendsto (fun N : ℕ ↦ ((symCubicFundSet N).ncard : ℝ) / (N : ℝ))
      atTop (nhds (3 / Real.pi ^ 2)) := by
  have hP_lim : Tendsto
      (fun Y : ℕ ↦ (Real.pi ^ 2 / 12) * ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2)
      atTop (nhds (3 / Real.pi ^ 2)) := by
    have h := tendsto_prod_primesUpTo_sq.const_mul (Real.pi ^ 2 / 12)
    have hval : Real.pi ^ 2 / 12 * (36 / Real.pi ^ 4) = 3 / Real.pi ^ 2 := by
      field_simp [Real.pi_pos.ne']
      ring
    rwa [hval] at h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp hP_lim (ε / 3) (by positivity)
  let Y : ℕ := max (max 5 Y₁) (Nat.ceil ((75000000 / ε) ^ 2) + 1)
  have hY5 : 5 ≤ Y := (le_max_left 5 Y₁).trans (le_max_left _ _)
  have hY2 : 2 ≤ Y := by omega
  have hY_ge1 : Y₁ ≤ Y := (le_max_right 5 Y₁).trans (le_max_left _ _)
  have hP_dist := hY₁ Y hY_ge1
  rw [Real.dist_eq, abs_lt] at hP_dist
  have htail : 25000000 / Real.sqrt (Y : ℝ) < ε / 3 := by
    have hsq_lt : (75000000 / ε) ^ 2 < (Y : ℝ) := by
      have hc : (75000000 / ε) ^ 2 ≤ (Nat.ceil ((75000000 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hge : (Nat.ceil ((75000000 / ε) ^ 2) + 1 : ℕ) ≤ Y := le_max_right _ _
      have hgeR : (Nat.ceil ((75000000 / ε) ^ 2) : ℝ) + 1 ≤ (Y : ℝ) := by exact_mod_cast hge
      linarith
    have hsqrt_gt : 75000000 / ε < Real.sqrt (Y : ℝ) :=
      (Real.lt_sqrt (by positivity)).mpr hsq_lt
    have hsqrt_pos : 0 < Real.sqrt (Y : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Y))
    rw [div_lt_iff₀ hsqrt_pos]
    have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  obtain ⟨hfin_loc, hloc_lim⟩ := tendsto_symCubicLocalSet_div hY2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hloc_lim (ε / 3) (by positivity)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_left 1 N₀).trans hN)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hloc_dist := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [Real.dist_eq, abs_lt] at hloc_dist
  have hsub : symCubicFundSet N ⊆ symCubicLocalSet Y N :=
    symCubicFundSet_subset_symCubicLocalSet Y N
  have hcard_eq : (symCubicLocalSet Y N).ncard =
      (symCubicFundSet N).ncard + (symCubicLocalSet Y N \ symCubicFundSet N).ncard := by
    have hunion : symCubicFundSet N ∪ (symCubicLocalSet Y N \ symCubicFundSet N) =
        symCubicLocalSet Y N := Set.union_sdiff_cancel hsub
    calc (symCubicLocalSet Y N).ncard
        = (symCubicFundSet N ∪ (symCubicLocalSet Y N \ symCubicFundSet N)).ncard := by
            rw [hunion]
      _ = (symCubicFundSet N).ncard + (symCubicLocalSet Y N \ symCubicFundSet N).ncard :=
          Set.ncard_union_eq disjoint_sdiff_self_right (finite_symCubicFundSet N)
            ((hfin_loc N).subset Set.sdiff_subset)
  have hdiff_le : ((symCubicLocalSet Y N).ncard : ℝ) / (N : ℝ) -
      ((symCubicFundSet N).ncard : ℝ) / (N : ℝ) ≤ 25000000 / Real.sqrt (Y : ℝ) := by
    have hcast : ((symCubicLocalSet Y N).ncard : ℝ) - ((symCubicFundSet N).ncard : ℝ) =
        ((symCubicLocalSet Y N \ symCubicFundSet N).ncard : ℝ) := by
      have : ((symCubicLocalSet Y N).ncard : ℝ) =
          ((symCubicFundSet N).ncard : ℝ) +
            ((symCubicLocalSet Y N \ symCubicFundSet N).ncard : ℝ) := by
        exact_mod_cast hcard_eq
      linarith
    rw [← sub_div, hcast]
    have hbd := card_symCubicLocalSet_sdiff_fund_le hY5 N
    exact (div_le_div_of_nonneg_right hbd hNR.le).trans_eq (by field_simp [hNR.ne'])
  have hdiff_nonneg : ((symCubicFundSet N).ncard : ℝ) / (N : ℝ) ≤
      ((symCubicLocalSet Y N).ncard : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (hfin_loc N))) hNR.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Part 3: Elementary Density of Negative Fundamental Discriminants -/

private def goodZMod (r : ℕ) (S : Finset ℕ) [NeZero (primeSqModulus S)] :
    Finset (ZMod (primeSqModulus S)) :=
  Finset.univ.filter fun x ↦
    ZMod.castHom (dvd_four_primeSqModulus S) (ZMod 4) x = (r : ZMod 4) ∧
    ∀ (p : ℕ) (hp : p ∈ S), ZMod.castHom (dvd_primeSqModulus hp) (ZMod (p ^ 2)) x ≠ 0

private theorem zmod_hom_eq {m : ℕ} [NeZero m] {R : Type*} [CommRing R]
    (f g : ZMod m →+* R) : f = g := by
  ext x
  have h1 : f ((x.val : ℕ) : ZMod m) = g ((x.val : ℕ) : ZMod m) := by
    rw [map_natCast, map_natCast]
  rwa [ZMod.natCast_zmod_val] at h1

private theorem primeSqModulus_eq (S : Finset ℕ) :
    primeSqModulus S = 4 * ∏ p ∈ S, p ^ 2 := rfl

private theorem card_goodZMod (r : ℕ) :
    ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2) → [NeZero (primeSqModulus S)] →
      (goodZMod r S).card = ∏ p ∈ S, (p ^ 2 - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    have hM : primeSqModulus ∅ = 4 := by simp [primeSqModulus_eq]
    let e4 : ZMod (primeSqModulus ∅) ≃+* ZMod 4 := ZMod.ringEquivCongr hM
    have hcast_eq : ZMod.castHom (dvd_four_primeSqModulus ∅) (ZMod 4) = e4.toRingHom :=
      zmod_hom_eq _ _
    have hset : goodZMod r ∅ = {e4.symm (r : ZMod 4)} := by
      ext x
      simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, Finset.mem_singleton, hcast_eq]
      exact ⟨fun hx ↦ by rw [← hx]; exact (e4.symm_apply_apply x).symm,
        fun hx ↦ by rw [hx]; exact e4.apply_symm_apply _⟩
    rw [hset, Finset.card_singleton, Finset.prod_empty]
  | insert q s hqs ih =>
    intro hS _
    have hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := (hS q (Finset.mem_insert_self q s)).1
    have hq2 : q ≠ 2 := (hS q (Finset.mem_insert_self q s)).2
    have : NeZero (primeSqModulus s) := ⟨(primeSqModulus_pos hs).ne'⟩
    have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
    have hMeq : primeSqModulus (insert q s) = q ^ 2 * primeSqModulus s := by
      simp only [primeSqModulus_eq, Finset.prod_insert hqs]; ring
    have hcop : Nat.Coprime (q ^ 2) (primeSqModulus s) := by
      rw [primeSqModulus_eq]
      refine Nat.Coprime.mul_right ?_ ?_
      · exact (hq.coprime_iff_not_dvd.mpr fun h ↦
          hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).pow 2 2
      · refine Nat.Coprime.prod_right fun p hp ↦ ?_
        have hne : q ≠ p := fun h ↦ hqs (h ▸ hp)
        exact ((Nat.coprime_primes hq (hs p hp).1).mpr hne).pow 2 2
    let e : ZMod (primeSqModulus (insert q s)) ≃+* ZMod (q ^ 2) × ZMod (primeSqModulus s) :=
      (ZMod.ringEquivCongr hMeq).trans (ZMod.chineseRemainder hcop)
    let Uq : Finset (ZMod (q ^ 2)) := Finset.univ.filter fun y ↦ y ≠ 0
    have hcard_bij : (goodZMod r (insert q s)).card = (Uq ×ˢ goodZMod r s).card := by
      refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
        (fun x₁ _ x₂ _ h ↦ e.injective h) (fun yz hyz ↦ ?_)
      · simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_product]
        have hf4 : (ZMod.castHom (dvd_four_primeSqModulus s) (ZMod 4)).comp
            ((RingHom.snd (ZMod (q ^ 2)) (ZMod (primeSqModulus s))).comp e.toRingHom) =
            ZMod.castHom (dvd_four_primeSqModulus (insert q s)) (ZMod 4) := zmod_hom_eq _ _
        have hfq : (RingHom.fst (ZMod (q ^ 2)) (ZMod (primeSqModulus s))).comp e.toRingHom =
            ZMod.castHom (dvd_primeSqModulus (Finset.mem_insert_self q s)) (ZMod (q ^ 2)) :=
          zmod_hom_eq _ _
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun p hp ↦ ?_⟩⟩
        · have h1 := congrArg
            (fun f : ZMod (primeSqModulus (insert q s)) →+* ZMod (q ^ 2) ↦ f x) hfq
          change (e x).1 = _ at h1
          rw [h1]
          exact hx.2 q (Finset.mem_insert_self q s)
        · have h1 := congrArg (fun f : ZMod (primeSqModulus (insert q s)) →+* ZMod 4 ↦ f x) hf4
          change (ZMod.castHom (dvd_four_primeSqModulus s) (ZMod 4)) (e x).2 = _ at h1
          rw [h1]
          exact hx.1
        · have hfp : (ZMod.castHom (dvd_primeSqModulus hp) (ZMod (p ^ 2))).comp
              ((RingHom.snd (ZMod (q ^ 2)) (ZMod (primeSqModulus s))).comp e.toRingHom) =
              ZMod.castHom (dvd_primeSqModulus (Finset.mem_insert_of_mem hp)) (ZMod (p ^ 2)) :=
            zmod_hom_eq _ _
          have h1 := congrArg
            (fun f : ZMod (primeSqModulus (insert q s)) →+* ZMod (p ^ 2) ↦ f x) hfp
          change (ZMod.castHom (dvd_primeSqModulus hp) (ZMod (p ^ 2))) (e x).2 = _ at h1
          rw [h1]
          exact hx.2 p (Finset.mem_insert_of_mem hp)
      · rw [Finset.mem_product] at hyz
        refine ⟨e.symm yz, ?_, e.apply_symm_apply yz⟩
        simp only [goodZMod, Uq, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
        have hf4 : (ZMod.castHom (dvd_four_primeSqModulus s) (ZMod 4)).comp
            ((RingHom.snd (ZMod (q ^ 2)) (ZMod (primeSqModulus s))).comp e.toRingHom) =
            ZMod.castHom (dvd_four_primeSqModulus (insert q s)) (ZMod 4) := zmod_hom_eq _ _
        have hfq : (RingHom.fst (ZMod (q ^ 2)) (ZMod (primeSqModulus s))).comp e.toRingHom =
            ZMod.castHom (dvd_primeSqModulus (Finset.mem_insert_self q s)) (ZMod (q ^ 2)) :=
          zmod_hom_eq _ _
        refine ⟨?_, fun p hp ↦ ?_⟩
        · have h1 := congrArg
            (fun f : ZMod (primeSqModulus (insert q s)) →+* ZMod 4 ↦ f (e.symm yz)) hf4
          change (ZMod.castHom (dvd_four_primeSqModulus s) (ZMod 4)) (e (e.symm yz)).2 = _ at h1
          rw [e.apply_symm_apply] at h1
          rw [← h1]
          exact hyz.2.1
        · rcases Finset.mem_insert.mp hp with rfl | hps
          · have h1 := congrArg
              (fun f : ZMod (primeSqModulus (insert p s)) →+* ZMod (p ^ 2) ↦ f (e.symm yz)) hfq
            change (e (e.symm yz)).1 = _ at h1
            rw [e.apply_symm_apply] at h1
            rw [← h1]
            exact hyz.1
          · have hfp : (ZMod.castHom (dvd_primeSqModulus hps) (ZMod (p ^ 2))).comp
                ((RingHom.snd (ZMod (q ^ 2)) (ZMod (primeSqModulus s))).comp e.toRingHom) =
                ZMod.castHom (dvd_primeSqModulus hp) (ZMod (p ^ 2)) := zmod_hom_eq _ _
            have h1 := congrArg
              (fun f : ZMod (primeSqModulus (insert q s)) →+* ZMod (p ^ 2) ↦ f (e.symm yz)) hfp
            change (ZMod.castHom (dvd_primeSqModulus hps) (ZMod (p ^ 2)))
              (e (e.symm yz)).2 = _ at h1
            rw [e.apply_symm_apply] at h1
            rw [← h1]
            exact hyz.2.2 p hps
    have hUq : Uq.card = q ^ 2 - 1 := by
      have hsub : Uq = (Finset.univ : Finset (ZMod (q ^ 2))).erase 0 := by
        ext y; simp only [Uq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true]
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    rw [hcard_bij, Finset.card_product, hUq, ih hs, Finset.prod_insert hqs]

private def sqfMod4Finset (r X : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 X).filter fun d ↦ Squarefree d ∧ d % 4 = r

private def roughMod4Finset (r Y X : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 X).filter fun d ↦ d % 4 = r ∧ ∀ p ∈ oddPrimesUpTo Y, ¬ (p ^ 2 ∣ d)

private theorem card_Ioo_mod_bounds {Q X a : ℕ} (hQ : 0 < Q) (ha0 : 0 < a) (haQ : a < Q) :
    X / Q ≤ ((Finset.Ioo 0 X).filter (fun d ↦ d % Q = a)).card ∧
    ((Finset.Ioo 0 X).filter (fun d ↦ d % Q = a)).card ≤ X / Q + 1 := by
  let F := (Finset.Ioo 0 X).filter (fun d ↦ d % Q = a)
  constructor
  · have hmaps : ∀ k ∈ Finset.range (X / Q), k * Q + a ∈ F := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_Ioo]
      have h1 : (k + 1) * Q ≤ (X / Q) * Q := Nat.mul_le_mul_right Q hk
      have h2 : (X / Q) * Q ≤ X := Nat.div_mul_le_self X Q
      have hmod : (k * Q + a) % Q = a := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt haQ]
      exact ⟨⟨by omega, by nlinarith⟩, hmod⟩
    have hinj : Set.InjOn (fun k ↦ k * Q + a) (Finset.range (X / Q) : Set ℕ) := by
      intro k₁ _ k₂ _ heq
      dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_right hQ (by omega)
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
  · have hmaps : ∀ d ∈ F, d / Q ∈ Finset.range (X / Q + 1) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Ioo] at hd
      rw [Finset.mem_range]
      have : d / Q ≤ X / Q := Nat.div_le_div_right hd.1.2.le
      omega
    have hinj : Set.InjOn (fun d ↦ d / Q) (F : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      have h1 := Nat.div_add_mod d₁ Q
      have h2 := Nat.div_add_mod d₂ Q
      rw [heq] at h1
      omega
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

private theorem card_roughMod4_sdiff_sqf_le {r Y X : ℕ} (hr : r = 1 ∨ r = 3) (hY : 2 ≤ Y) :
    ((roughMod4Finset r Y X \ sqfMod4Finset r X).card : ℝ) ≤ (X : ℝ) / (Y : ℝ) := by
  have hsub : roughMod4Finset r Y X \ sqfMod4Finset r X ⊆
      (Finset.Ioc Y X).biUnion fun p ↦ (Finset.Ioo 0 X).filter fun d ↦ p ^ 2 ∣ d := by
    intro d hd
    rw [Finset.mem_sdiff, roughMod4Finset, sqfMod4Finset, Finset.mem_filter,
      Finset.mem_filter] at hd
    have hnsq : ¬ Squarefree d := fun hsq ↦ hd.2 ⟨hd.1.1, hsq, hd.1.2.1⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    have hex : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ d := by
      by_contra hall
      apply hnsq
      intro p hp hdvd
      apply hall
      refine ⟨p, hp, ?_⟩
      simpa only [sq] using hdvd
    obtain ⟨p, hp, hp2d⟩ := hex
    have hp2_ne : p ≠ 2 := by
      intro h2
      subst h2
      have h4 : 4 ∣ d := by simpa using hp2d
      omega
    have hp_gtY : Y < p := by
      by_contra hle
      have hmem : p ∈ oddPrimesUpTo Y := by
        change p ∈ (Finset.Icc 3 Y).filter Nat.Prime
        rw [Finset.mem_filter, Finset.mem_Icc]
        have := hp.two_le
        exact ⟨⟨by omega, by omega⟩, hp⟩
      exact hd.1.2.2 p hmem hp2d
    have hd_pos : 0 < d := (Finset.mem_Ioo.mp hd.1.1).1
    have hd_ltX : d < X := (Finset.mem_Ioo.mp hd.1.1).2
    have hp_leX : p ≤ X := by
      have hle : p ^ 2 ≤ d := Nat.le_of_dvd hd_pos hp2d
      have hpp : p ≤ p ^ 2 := by nlinarith
      omega
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_Ioc.mpr ⟨hp_gtY, hp_leX⟩, Finset.mem_filter.mpr ⟨hd.1.1, hp2d⟩⟩
  have hfib : ∀ p ∈ Finset.Ioc Y X,
      (((Finset.Ioo 0 X).filter fun d ↦ p ^ 2 ∣ d).card : ℝ) ≤ (X : ℝ) / (p : ℝ) ^ 2 := by
    intro p hp
    rw [Finset.mem_Ioc] at hp
    have hp_pos : 0 < p := by omega
    have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
    have hcard : ((Finset.Ioo 0 X).filter fun d ↦ p ^ 2 ∣ d).card ≤ X / p ^ 2 := by
      have hmaps : ∀ d ∈ (Finset.Ioo 0 X).filter (fun d ↦ p ^ 2 ∣ d),
          d / p ^ 2 ∈ Finset.Icc 1 (X / p ^ 2) := by
        intro d hd
        rw [Finset.mem_filter, Finset.mem_Ioo] at hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hd.1.1 hd.2) hp2_pos, Nat.div_le_div_right hd.1.2.le⟩
      have hinj : Set.InjOn (fun d ↦ d / p ^ 2)
          (((Finset.Ioo 0 X).filter fun d ↦ p ^ 2 ∣ d) : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
        have h1 := Nat.mul_div_cancel' hd₁.2
        have h2 := Nat.mul_div_cancel' hd₂.2
        rw [← h1, ← h2, heq]
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card_of_injOn _ hmaps hinj
    have hreal : ((X / p ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) ^ 2 := by
      have hp2R : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hp2R]
      exact_mod_cast Nat.div_mul_le_self X (p ^ 2)
    exact (Nat.cast_le.mpr hcard).trans hreal
  have htel : ∀ k : ℕ,
      ∑ n ∈ Finset.Ioc Y (Y + k), ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (Y : ℝ) - 1 / ((Y + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hins : Finset.Ioc Y (Y + (k + 1)) = insert (Y + k + 1) (Finset.Ioc Y (Y + k)) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : Y + k + 1 ∉ Finset.Ioc Y (Y + k) := by simp only [Finset.mem_Ioc]; omega
      rw [hins, Finset.sum_insert hnot, ih]
      have h1 : Y + k + 1 - 1 = Y + k := by omega
      have h2 : Y + (k + 1) = Y + k + 1 := by omega
      rw [h1, h2]; ring
  have hsum_inv : ∑ p ∈ Finset.Ioc Y X, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (Y : ℝ) := by
    by_cases hXY : X ≤ Y
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
    · obtain ⟨k, rfl⟩ : ∃ k, X = Y + k := ⟨X - Y, by omega⟩
      calc ∑ p ∈ Finset.Ioc Y (Y + k), (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ p ∈ Finset.Ioc Y (Y + k), ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [Finset.mem_Ioc] at hp
            have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
            have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
            rw [div_sub_div _ _ hp1_pos.ne' hp_pos.ne', one_mul, mul_one, hcast,
              show (p : ℝ) - ((p : ℝ) - 1) = 1 by ring]
            exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        _ = 1 / (Y : ℝ) - 1 / ((Y + k : ℕ) : ℝ) := htel k
        _ ≤ 1 / (Y : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((Y + k : ℕ) : ℝ) by positivity]
  calc ((roughMod4Finset r Y X \ sqfMod4Finset r X).card : ℝ)
      ≤ (((Finset.Ioc Y X).biUnion fun p ↦
            (Finset.Ioo 0 X).filter fun d ↦ p ^ 2 ∣ d).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Finset.Ioc Y X, (((Finset.Ioo 0 X).filter fun d ↦ p ^ 2 ∣ d).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.Ioc Y X, (X : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum hfib
    _ = (X : ℝ) * ∑ p ∈ Finset.Ioc Y X, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (X : ℝ) * (1 / (Y : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv (Nat.cast_nonneg X)
    _ = (X : ℝ) / (Y : ℝ) := by ring

private theorem tendsto_roughMod4Finset_div {r Y : ℕ} (hr : r = 1 ∨ r = 3) :
    Tendsto (fun X : ℕ ↦ ((roughMod4Finset r Y X).card : ℝ) / (X : ℝ))
      atTop (nhds ((1 / 4 : ℝ) * ∏ p ∈ oddPrimesUpTo Y, (1 - 1 / (p : ℝ) ^ 2))) := by
  let S := oddPrimesUpTo Y
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    change p ∈ (Finset.Icc 3 Y).filter Nat.Prime at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, by omega⟩
  let Q := primeSqModulus S
  have hQpos : 0 < Q := primeSqModulus_pos hS
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hmem_good : ∀ d : ℕ, (d : ZMod Q) ∈ goodZMod r S ↔
      d % 4 = r ∧ ∀ p ∈ S, ¬ (p ^ 2 ∣ d) := by
    intro d
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and, map_natCast]
    have h4 : ((d : ZMod 4) = (r : ZMod 4)) ↔ d % 4 = r := by
      rw [ZMod.natCast_eq_natCast_iff', show r % 4 = r by omega]
    rw [h4]
    refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
    exact not_congr (ZMod.natCast_eq_zero_iff d (p ^ 2))
  have hcard_eq : ∀ X : ℕ, (roughMod4Finset r Y X).card =
      ∑ x ∈ goodZMod r S, ((Finset.Ioo 0 X).filter (fun d ↦ d % Q = x.val)).card := by
    intro X
    have hpart : roughMod4Finset r Y X =
        (goodZMod r S).biUnion fun x ↦ (Finset.Ioo 0 X).filter (fun d ↦ d % Q = x.val) := by
      ext d
      simp only [roughMod4Finset, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hd_Ioo, hmod, hndvd⟩
        refine ⟨(d : ZMod Q), (hmem_good d).mpr ⟨hmod, hndvd⟩, hd_Ioo, ?_⟩
        rw [ZMod.val_natCast]
      · rintro ⟨x, hx, hd_Ioo, hmod⟩
        have hcast : (d : ZMod Q) = x := by
          rw [← ZMod.natCast_mod d Q, hmod, ZMod.natCast_zmod_val]
        exact ⟨hd_Ioo, (hmem_good d).mp (hcast ▸ hx)⟩
    rw [hpart, Finset.card_biUnion]
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_filter] at hd₁ hd₂
    exact hne (ZMod.val_injective Q (hd₁.2.symm.trans hd₂.2))
  have hx_pos : ∀ x ∈ goodZMod r S, 0 < x.val := by
    intro x hx
    by_contra h0
    have hxval0 : x.val = 0 := by omega
    have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, hxval0, Nat.cast_zero]
    simp only [goodZMod, Finset.mem_filter, Finset.mem_univ, true_and, hx0, map_zero] at hx
    have h4 : (0 : ZMod 4) = (r : ZMod 4) := hx.1
    have hmod := (ZMod.natCast_eq_natCast_iff' 0 r 4).mp (by simpa using h4)
    omega
  have hcard_bounds : ∀ X : ℕ,
      (goodZMod r S).card * (X / Q) ≤ (roughMod4Finset r Y X).card ∧
      (roughMod4Finset r Y X).card ≤ (goodZMod r S).card * (X / Q + 1) := by
    intro X
    rw [hcard_eq X]
    constructor
    · calc (goodZMod r S).card * (X / Q)
          = ∑ _x ∈ goodZMod r S, (X / Q) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ goodZMod r S, ((Finset.Ioo 0 X).filter (fun d ↦ d % Q = x.val)).card :=
            Finset.sum_le_sum fun x hx ↦
              (card_Ioo_mod_bounds hQpos (hx_pos x hx) (ZMod.val_lt x)).1
    · calc ∑ x ∈ goodZMod r S, ((Finset.Ioo 0 X).filter (fun d ↦ d % Q = x.val)).card
          ≤ ∑ _x ∈ goodZMod r S, (X / Q + 1) :=
            Finset.sum_le_sum fun x hx ↦
              (card_Ioo_mod_bounds hQpos (hx_pos x hx) (ZMod.val_lt x)).2
        _ = (goodZMod r S).card * (X / Q + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hdens : ((goodZMod r S).card : ℝ) / (Q : ℝ) =
      (1 / 4 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [card_goodZMod r S hS]
    have hQcast : (Q : ℝ) = 4 * ∏ p ∈ S, (p : ℝ) ^ 2 := by
      simp only [Q, primeSqModulus_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod, Nat.cast_pow]
    rw [hQcast, Nat.cast_prod]
    calc (∏ p ∈ S, ((p ^ 2 - 1 : ℕ) : ℝ)) / (4 * ∏ p ∈ S, (p : ℝ) ^ 2)
        = (1 / 4 : ℝ) * ((∏ p ∈ S, ((p ^ 2 - 1 : ℕ) : ℝ)) / (∏ p ∈ S, (p : ℝ) ^ 2)) := by ring
      _ = (1 / 4 : ℝ) * ∏ p ∈ S, (((p ^ 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
          rw [Finset.prod_div_distrib]
      _ = (1 / 4 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
          congr 1
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS p hp).1.pos
          have hp1 : 1 ≤ p ^ 2 := one_le_pow₀ (hS p hp).1.one_lt.le
          rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
          field_simp [hp_pos.ne']
  rw [← hdens, Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := ((goodZMod r S).card : ℝ) + 1
  refine ⟨max 1 (Nat.ceil (C / ε) + 1), fun X hX ↦ ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hX)
  have hXR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hXpos
  have hCX : C / (X : ℝ) < ε := by
    have hge : (Nat.ceil (C / ε) + 1 : ℕ) ≤ X := (le_max_right _ _).trans hX
    have hlt : C / ε < (X : ℝ) := by
      have hc : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
      have hgeR : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hge
      linarith
    rw [div_lt_iff₀ hXR]
    have hmul := (div_lt_iff₀ hε).mp hlt
    linarith
  obtain ⟨hlo, hhi⟩ := hcard_bounds X
  have hdiv_hi : ((X / Q : ℕ) : ℝ) ≤ (X : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_posR]
    exact_mod_cast Nat.div_mul_le_self X Q
  have hdiv_lo : (X : ℝ) / (Q : ℝ) - 1 ≤ ((X / Q : ℕ) : ℝ) := by
    have h1 : X < (X / Q + 1) * Q := by
      have hrem : X % Q < Q := Nat.mod_lt X hQpos
      have hdm : Q * (X / Q) + X % Q = X := Nat.div_add_mod X Q
      nlinarith
    have h1R : (X : ℝ) ≤ (((X / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by exact_mod_cast h1.le
    rw [sub_le_iff_le_add, div_le_iff₀ hQ_posR]
    linarith
  have hloR : ((goodZMod r S).card : ℝ) * ((X : ℝ) / (Q : ℝ) - 1) ≤
      ((roughMod4Finset r Y X).card : ℝ) := by
    have h1 : ((goodZMod r S).card : ℝ) * ((X / Q : ℕ) : ℝ) ≤
        ((roughMod4Finset r Y X).card : ℝ) := by exact_mod_cast hlo
    exact (mul_le_mul_of_nonneg_left hdiv_lo (Nat.cast_nonneg _)).trans h1
  have hhiR : ((roughMod4Finset r Y X).card : ℝ) ≤
      ((goodZMod r S).card : ℝ) * ((X : ℝ) / (Q : ℝ) + 1) := by
    have h1 : ((roughMod4Finset r Y X).card : ℝ) ≤
        ((goodZMod r S).card : ℝ) * (((X / Q : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hlo_div : ((goodZMod r S).card : ℝ) / (Q : ℝ) - ((goodZMod r S).card : ℝ) / (X : ℝ) ≤
      ((roughMod4Finset r Y X).card : ℝ) / (X : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hloR hXR.le
    have heq : ((goodZMod r S).card : ℝ) * ((X : ℝ) / (Q : ℝ) - 1) / (X : ℝ) =
        ((goodZMod r S).card : ℝ) / (Q : ℝ) - ((goodZMod r S).card : ℝ) / (X : ℝ) := by
      field_simp [hXR.ne', hQ_posR.ne']
    rwa [heq] at h1
  have hhi_div : ((roughMod4Finset r Y X).card : ℝ) / (X : ℝ) ≤
      ((goodZMod r S).card : ℝ) / (Q : ℝ) + ((goodZMod r S).card : ℝ) / (X : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hhiR hXR.le
    have heq : ((goodZMod r S).card : ℝ) * ((X : ℝ) / (Q : ℝ) + 1) / (X : ℝ) =
        ((goodZMod r S).card : ℝ) / (Q : ℝ) + ((goodZMod r S).card : ℝ) / (X : ℝ) := by
      field_simp [hXR.ne', hQ_posR.ne']
    rwa [heq] at h1
  have hC_ge : ((goodZMod r S).card : ℝ) / (X : ℝ) < ε := by
    have h1 : ((goodZMod r S).card : ℝ) / (X : ℝ) ≤ C / (X : ℝ) :=
      div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hXR.le
    exact h1.trans_lt hCX
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem tendsto_sqfMod4Finset_div {r : ℕ} (hr : r = 1 ∨ r = 3) :
    Tendsto (fun X : ℕ ↦ ((sqfMod4Finset r X).card : ℝ) / (X : ℝ))
      atTop (nhds (2 / Real.pi ^ 2)) := by
  have hP_lim : Tendsto
      (fun Y : ℕ ↦ (1 / 4 : ℝ) * ∏ p ∈ oddPrimesUpTo Y, (1 - 1 / (p : ℝ) ^ 2))
      atTop (nhds (2 / Real.pi ^ 2)) := by
    have h := tendsto_prod_oddPrimesUpTo.const_mul (1 / 4 : ℝ)
    have hval : (1 / 4 : ℝ) * (8 / Real.pi ^ 2) = 2 / Real.pi ^ 2 := by ring
    rwa [hval] at h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp hP_lim (ε / 3) (by positivity)
  let Y : ℕ := max (max 2 Y₁) (Nat.ceil (3 / ε) + 1)
  have hY2 : 2 ≤ Y := (le_max_left 2 Y₁).trans (le_max_left _ _)
  have hY_ge1 : Y₁ ≤ Y := (le_max_right 2 Y₁).trans (le_max_left _ _)
  have hP_dist := hY₁ Y hY_ge1
  rw [Real.dist_eq, abs_lt] at hP_dist
  have htail : 1 / (Y : ℝ) < ε / 3 := by
    have hlt : 3 / ε < (Y : ℝ) := by
      have hc : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
      have hge : (Nat.ceil (3 / ε) + 1 : ℕ) ≤ Y := le_max_right _ _
      have hgeR : (Nat.ceil (3 / ε) : ℝ) + 1 ≤ (Y : ℝ) := by exact_mod_cast hge
      linarith
    have hYR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    rw [div_lt_iff₀ hYR]
    have hmul := (div_lt_iff₀ hε).mp hlt
    linarith
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp (tendsto_roughMod4Finset_div (Y := Y) hr)
    (ε / 3) (by positivity)
  refine ⟨max 1 X₀, fun X hX ↦ ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hX)
  have hXR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hXpos
  have hrough_dist := hX₀ X ((le_max_right _ _).trans hX)
  rw [Real.dist_eq, abs_lt] at hrough_dist
  have hsub : sqfMod4Finset r X ⊆ roughMod4Finset r Y X := by
    intro d hd
    rw [sqfMod4Finset, Finset.mem_filter] at hd
    rw [roughMod4Finset, Finset.mem_filter]
    refine ⟨hd.1, hd.2.2, fun p hp hp2d ↦ ?_⟩
    change p ∈ (Finset.Icc 3 Y).filter Nat.Prime at hp
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact (Nat.squarefree_iff_prime_squarefree.mp hd.2.1 p hpp) (by simpa only [sq] using hp2d)
  have hcard_eq : (roughMod4Finset r Y X).card =
      (roughMod4Finset r Y X \ sqfMod4Finset r X).card + (sqfMod4Finset r X).card := by
    have hunion := Finset.sdiff_union_of_subset hsub
    calc (roughMod4Finset r Y X).card
        = (roughMod4Finset r Y X \ sqfMod4Finset r X ∪ sqfMod4Finset r X).card := by rw [hunion]
      _ = (roughMod4Finset r Y X \ sqfMod4Finset r X).card + (sqfMod4Finset r X).card :=
          Finset.card_union_of_disjoint disjoint_sdiff_self_left
  have hdiff_le : ((roughMod4Finset r Y X).card : ℝ) / (X : ℝ) -
      ((sqfMod4Finset r X).card : ℝ) / (X : ℝ) ≤ 1 / (Y : ℝ) := by
    have hcast : ((roughMod4Finset r Y X).card : ℝ) - ((sqfMod4Finset r X).card : ℝ) =
        ((roughMod4Finset r Y X \ sqfMod4Finset r X).card : ℝ) := by
      have : ((roughMod4Finset r Y X).card : ℝ) =
          ((roughMod4Finset r Y X \ sqfMod4Finset r X).card : ℝ) +
            ((sqfMod4Finset r X).card : ℝ) := by exact_mod_cast hcard_eq
      linarith
    rw [← sub_div, hcast]
    have hbd := card_roughMod4_sdiff_sqf_le (X := X) hr hY2
    exact (div_le_div_of_nonneg_right hbd hXR.le).trans_eq (by field_simp [hXR.ne'])
  have hle : ((sqfMod4Finset r X).card : ℝ) / (X : ℝ) ≤
      ((roughMod4Finset r Y X).card : ℝ) / (X : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hXR.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem tendsto_sqfMod4_div_scale {r a b : ℕ} (hr : r = 1 ∨ r = 3) (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ ((sqfMod4Finset r ((N + b) / a)).card : ℝ) / (N : ℝ))
      atTop (nhds ((2 / Real.pi ^ 2) / (a : ℝ))) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hdiv_atTop : Tendsto (fun N : ℕ ↦ (N + b) / a) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    exact ⟨M * a, fun N hN ↦ (Nat.le_div_iff_mul_le ha).mpr (by omega)⟩
  have h1 : Tendsto
      (fun N : ℕ ↦ ((sqfMod4Finset r ((N + b) / a)).card : ℝ) / (((N + b) / a : ℕ) : ℝ))
      atTop (nhds (2 / Real.pi ^ 2)) :=
    (tendsto_sqfMod4Finset_div hr).comp hdiv_atTop
  have h2 : Tendsto (fun N : ℕ ↦ (((N + b) / a : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds (1 / (a : ℝ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := (b : ℝ) / (a : ℝ) + 2
    refine ⟨max 1 (Nat.ceil (C / ε) + 1), fun N hN ↦ ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hN)
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hCN : C / (N : ℝ) < ε := by
      have hge : (Nat.ceil (C / ε) + 1 : ℕ) ≤ N := (le_max_right _ _).trans hN
      have hlt : C / ε < (N : ℝ) := by
        have hc : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
        have hgeR : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hge
        linarith
      rw [div_lt_iff₀ hNR]
      have hmul := (div_lt_iff₀ hε).mp hlt
      linarith
    have hhi : (((N + b) / a : ℕ) : ℝ) ≤ ((N : ℝ) + (b : ℝ)) / (a : ℝ) := by
      rw [le_div_iff₀ haR]
      exact_mod_cast Nat.div_mul_le_self (N + b) a
    have hlo : ((N : ℝ) + (b : ℝ)) / (a : ℝ) - 1 ≤ (((N + b) / a : ℕ) : ℝ) := by
      have hlt : N + b < ((N + b) / a + 1) * a := by
        have hrem : (N + b) % a < a := Nat.mod_lt (N + b) ha
        have hdm : a * ((N + b) / a) + (N + b) % a = N + b := Nat.div_add_mod (N + b) a
        nlinarith
      have hltR : (N : ℝ) + (b : ℝ) ≤ ((((N + b) / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
        exact_mod_cast hlt.le
      rw [sub_le_iff_le_add, div_le_iff₀ haR]
      linarith
    have hlo_div : 1 / (a : ℝ) - C / (N : ℝ) ≤ (((N + b) / a : ℕ) : ℝ) / (N : ℝ) := by
      have hstep := div_le_div_of_nonneg_right hlo hNR.le
      have heq : (((N : ℝ) + (b : ℝ)) / (a : ℝ) - 1) / (N : ℝ) =
          1 / (a : ℝ) + ((b : ℝ) / (a : ℝ) - 1) / (N : ℝ) := by
        field_simp [hNR.ne', haR.ne']; ring
      rw [heq] at hstep
      have hCbound : -C / (N : ℝ) ≤ ((b : ℝ) / (a : ℝ) - 1) / (N : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hNR.le
        have hba : (0 : ℝ) ≤ (b : ℝ) / (a : ℝ) := by positivity
        dsimp only [C]; linarith
      linarith [neg_div (N : ℝ) C]
    have hhi_div : (((N + b) / a : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (a : ℝ) + C / (N : ℝ) := by
      have hstep := div_le_div_of_nonneg_right hhi hNR.le
      have heq : (((N : ℝ) + (b : ℝ)) / (a : ℝ)) / (N : ℝ) =
          1 / (a : ℝ) + ((b : ℝ) / (a : ℝ)) / (N : ℝ) := by field_simp [hNR.ne', haR.ne']
      rw [heq] at hstep
      have hCbound : ((b : ℝ) / (a : ℝ)) / (N : ℝ) ≤ C / (N : ℝ) :=
        div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hNR.le
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hmul := h1.mul h2
  have hlim : (2 / Real.pi ^ 2) * (1 / (a : ℝ)) = (2 / Real.pi ^ 2) / (a : ℝ) := by ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop a] with N hN
  have hpos : (0 : ℝ) < (((N + b) / a : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos (by omega : a ≤ N + b) ha
  field_simp [hpos.ne']

private theorem squarefree_two_mul_iff {k : ℕ} (hk : k % 2 = 1) :
    Squarefree (2 * k) ↔ Squarefree k := by
  constructor
  · exact Squarefree.of_mul_right
  · intro hsf
    rw [Nat.squarefree_iff_prime_squarefree] at hsf ⊢
    intro p hp hp2
    have hpp : p.Prime := hp
    by_cases hp2eq : p = 2
    · subst hp2eq
      have : 2 ∣ k := by omega
      omega
    · have hcop : Nat.Coprime (p * p) 2 :=
        ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2eq).mul_left
          ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2eq)
      exact hsf p hp (hcop.dvd_of_dvd_mul_left hp2)

/-- Density of negative fundamental discriminants `-Δ ∈ (-N, 0)`: `F⁻(N) / N → 3 / π²`. -/
theorem tendsto_negFundDiscrCount_div :
    Tendsto
      (fun N : ℕ ↦
        (((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).card : ℝ) /
          (N : ℝ))
      atTop (nhds (3 / Real.pi ^ 2)) := by
  let A (N : ℕ) := sqfMod4Finset 3 N
  let B (N : ℕ) := (sqfMod4Finset 1 ((N + 3) / 4)).image (4 * ·)
  let C₁ (N : ℕ) := (sqfMod4Finset 1 ((N + 7) / 8)).image (8 * ·)
  let C₃ (N : ℕ) := (sqfMod4Finset 3 ((N + 7) / 8)).image (8 * ·)
  have hcard_part : ∀ N : ℕ,
      ((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).card =
        (sqfMod4Finset 3 N).card +
        (sqfMod4Finset 1 ((N + 3) / 4)).card +
        (sqfMod4Finset 1 ((N + 7) / 8)).card +
        (sqfMod4Finset 3 ((N + 7) / 8)).card := by
    intro N
    have hset : (Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ))) =
        ((A N ∪ B N) ∪ C₁ N) ∪ C₃ N := by
      ext Δ
      simp only [A, B, C₁, C₃, sqfMod4Finset, Finset.mem_filter, Finset.mem_Ioo,
        Finset.mem_union, Finset.mem_image, Int.isFundamentalDiscr_iff_squarefree]
      constructor
      · rintro ⟨⟨h0, hN⟩, ⟨hmod1, hsf⟩ | ⟨hmod0, hsf, hmod4⟩⟩
        · refine Or.inl (Or.inl (Or.inl ⟨⟨h0, hN⟩, ?_, by omega⟩))
          simpa using Int.squarefree_natAbs.mpr hsf
        · set m : ℕ := Δ / 4
          have hΔ4 : Δ = 4 * m := by omega
          have hm_pos : 0 < m := by omega
          have hm_cast : -(Δ : ℤ) / 4 = -(m : ℤ) := by omega
          rw [hm_cast] at hsf hmod4
          have hsfm : Squarefree m := by simpa using Int.squarefree_natAbs.mpr hsf
          rcases hmod4 with hm2 | hm3
          · set k : ℕ := m / 2
            have hm2k : m = 2 * k := by omega
            have hk_odd : k % 2 = 1 := by
              by_contra hnot
              have h4m : 4 ∣ m := by omega
              have := Nat.squarefree_iff_prime_squarefree.mp hsfm 2 Nat.prime_two
              exact this (by omega)
            have hsfk : Squarefree k := (squarefree_two_mul_iff hk_odd).mp (hm2k ▸ hsfm)
            have hk_pos : 0 < k := by omega
            have hk_lt : k < (N + 7) / 8 := by omega
            by_cases hk1 : k % 4 = 1
            · exact Or.inl (Or.inr ⟨k, ⟨⟨hk_pos, hk_lt⟩, hsfk, hk1⟩, by omega⟩)
            · exact Or.inr ⟨k, ⟨⟨hk_pos, hk_lt⟩, hsfk, by omega⟩, by omega⟩
          · exact Or.inl (Or.inl (Or.inr ⟨m, ⟨⟨hm_pos, by omega⟩, hsfm, by omega⟩, by omega⟩))
      · rintro (((⟨⟨h0, hN⟩, hsf, hmod⟩ | ⟨m, ⟨⟨hm0, hmN⟩, hsfm, hmmod⟩, rfl⟩) |
            ⟨k, ⟨⟨hk0, hkN⟩, hsfk, hkmod⟩, rfl⟩) |
            ⟨k, ⟨⟨hk0, hkN⟩, hsfk, hkmod⟩, rfl⟩)
        · refine ⟨⟨h0, hN⟩, Or.inl ⟨by omega, (Int.squarefree_natCast.mpr hsf).neg⟩⟩
        · refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, ?_, Or.inr (by omega)⟩⟩
          have hdiv : -((4 * m : ℕ) : ℤ) / 4 = -(m : ℤ) := by omega
          rw [hdiv]
          exact (Int.squarefree_natCast.mpr hsfm).neg
        · refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, ?_, Or.inl (by omega)⟩⟩
          have hdiv : -((8 * k : ℕ) : ℤ) / 4 = -((2 * k : ℕ) : ℤ) := by omega
          rw [hdiv]
          exact (Int.squarefree_natCast.mpr ((squarefree_two_mul_iff (by omega)).mpr hsfk)).neg
        · refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, ?_, Or.inl (by omega)⟩⟩
          have hdiv : -((8 * k : ℕ) : ℤ) / 4 = -((2 * k : ℕ) : ℤ) := by omega
          rw [hdiv]
          exact (Int.squarefree_natCast.mpr ((squarefree_two_mul_iff (by omega)).mpr hsfk)).neg
    have hdisj1 : Disjoint (A N) (B N) := by
      rw [Finset.disjoint_left]
      intro Δ hA hB
      simp only [A, B, sqfMod4Finset, Finset.mem_filter, Finset.mem_image] at hA hB
      obtain ⟨m, _, rfl⟩ := hB
      omega
    have hdisj2 : Disjoint (A N ∪ B N) (C₁ N) := by
      rw [Finset.disjoint_left]
      intro Δ hAB hC
      simp only [A, B, C₁, sqfMod4Finset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image] at hAB hC
      obtain ⟨k, ⟨_, _, hkmod⟩, rfl⟩ := hC
      rcases hAB with hA | ⟨m, ⟨_, _, hmmod⟩, hm_eq⟩
      · omega
      · omega
    have hdisj3 : Disjoint ((A N ∪ B N) ∪ C₁ N) (C₃ N) := by
      rw [Finset.disjoint_left]
      intro Δ hABC hC
      simp only [A, B, C₁, C₃, sqfMod4Finset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image] at hABC hC
      obtain ⟨k, ⟨_, _, hkmod⟩, rfl⟩ := hC
      rcases hABC with (hA | ⟨m, ⟨_, _, hmmod⟩, hm_eq⟩) | ⟨k', ⟨_, _, hk'mod⟩, hk'_eq⟩
      · omega
      · omega
      · omega
    rw [hset, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1]
    have hBcard : (B N).card = (sqfMod4Finset 1 ((N + 3) / 4)).card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ by omega
    have hC1card : (C₁ N).card = (sqfMod4Finset 1 ((N + 7) / 8)).card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ by omega
    have hC3card : (C₃ N).card = (sqfMod4Finset 3 ((N + 7) / 8)).card :=
      Finset.card_image_of_injective _ fun _ _ h ↦ by omega
    rw [hBcard, hC1card, hC3card]
  have hsum := (((tendsto_sqfMod4Finset_div (r := 3) (Or.inr rfl)).add
    (tendsto_sqfMod4_div_scale (r := 1) (a := 4) (b := 3) (Or.inl rfl) (by omega))).add
    (tendsto_sqfMod4_div_scale (r := 1) (a := 8) (b := 7) (Or.inl rfl) (by omega))).add
    (tendsto_sqfMod4_div_scale (r := 3) (a := 8) (b := 7) (Or.inr rfl) (by omega))
  have hlim : 2 / Real.pi ^ 2 + (2 / Real.pi ^ 2) / (4 : ℕ) +
      (2 / Real.pi ^ 2) / (8 : ℕ) + (2 / Real.pi ^ 2) / (8 : ℕ) = 3 / Real.pi ^ 2 := by
    push_cast; ring
  rw [hlim] at hsum
  refine hsum.congr fun N ↦ ?_
  rw [hcard_part N]
  push_cast
  ring

/-! ### Part 4: Davenport–Heilbronn `3`-Torsion Average -/

private theorem ncard_biUnion_finset_eq {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hsub : (t : Set α) ⊆ ((insert a t : Finset α) : Set α) :=
      Finset.coe_subset.mpr (Finset.subset_insert a t)
    have hdisj_t : (t : Set α).PairwiseDisjoint f := hdisj.subset hsub
    have hfin_t : ∀ b ∈ t, (f b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    have hfin_u : (⋃ b ∈ t, f b).Finite := t.finite_toSet.biUnion hfin_t
    have hdisj_at : Disjoint (f a) (⋃ b ∈ t, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ hat (h ▸ hb))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_at
      (hfin a (Finset.mem_insert_self a t)) hfin_u, Finset.sum_insert hat, ih hdisj_t hfin_t]

/-- **Davenport–Heilbronn `3`-torsion average** (1971): the average of `#Cl(ℚ(√(-Δ)))[3]` over
negative fundamental discriminants `-Δ ∈ (-N, 0)` tends to `2` as `N → ∞`. -/
theorem tendsto_imagQuadThreeTorsionCard_avg :
    Tendsto
      (fun N : ℕ ↦
        (∑ Δ ∈ (Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ))),
          ((if h : Δ = 0 then 0 else
            let _ : NeZero Δ := ⟨h⟩
            Nat.card
              {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) // c ^ 3 = 1} :
            ℕ) : ℝ)) /
        (((Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))).card : ℝ))
      atTop (nhds 2) := by
  let F (N : ℕ) : Finset ℕ :=
    (Finset.Ioo 0 N).filter (fun Δ : ℕ ↦ Int.IsFundamentalDiscr (-(Δ : ℤ)))
  let T (Δ : ℕ) : ℕ :=
    if h : Δ = 0 then 0 else
      let _ : NeZero Δ := ⟨h⟩
      Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) // c ^ 3 = 1}
  let fib (Δ : ℕ) : Set (SymCubic ℤ) :=
    {v | 0 < v.a ∧ v.hessianForm ∈ primitiveReducedForms Δ}
  have hpart : ∀ N : ℕ, symCubicFundSet N = ⋃ Δ ∈ F N, fib Δ := by
    intro N
    ext v
    simp only [mem_symCubicFundSet, Set.mem_iUnion, fib, F, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hva, hvred, hv0, hvN⟩, hfund⟩
      set Δ : ℕ := v.cubicDisc.toNat
      have hΔcast : (Δ : ℤ) = v.cubicDisc := Int.toNat_of_nonneg hv0.le
      have hΔpos : 0 < Δ := by omega
      have hΔlt : Δ < N := by omega
      have hfundΔ : Int.IsFundamentalDiscr (-(Δ : ℤ)) := by rwa [hΔcast]
      refine ⟨Δ, ⟨⟨hΔpos, hΔlt⟩, hfundΔ⟩, hva, ?_⟩
      rw [mem_primitiveReducedForms (by omega)]
      exact ⟨by rw [hΔcast, SymCubic.cubicDisc_def, neg_neg], hvred,
        isPrimitive_hessianForm_of_isFundamentalDiscr hfund⟩
    · rintro ⟨Δ, ⟨⟨hΔpos, hΔlt⟩, hfundΔ⟩, hva, hvmem⟩
      obtain ⟨hdisc, hvred, _⟩ := (mem_primitiveReducedForms (by omega)).mp hvmem
      have hcd : v.cubicDisc = (Δ : ℤ) := by rw [SymCubic.cubicDisc_def, hdisc, neg_neg]
      refine ⟨⟨hva, hvred, ?_, ?_⟩, ?_⟩
      · rw [hcd]; exact_mod_cast hΔpos
      · rw [hcd]; exact_mod_cast hΔlt
      · rwa [hcd]
  have hsum_fib : ∀ N : ℕ, (symCubicFundSet N).ncard = ∑ Δ ∈ F N, (fib Δ).ncard := by
    intro N
    rw [hpart N]
    refine ncard_biUnion_finset_eq (F N) fib ?_ ?_
    · intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      have h1pos : 0 < Δ₁ := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hΔ₁).1).1
      have h2pos : 0 < Δ₂ := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hΔ₂).1).1
      have hd₁ := ((mem_primitiveReducedForms (by omega)).mp hv₁.2).1
      have hd₂ := ((mem_primitiveReducedForms (by omega)).mp hv₂.2).1
      have : (-(Δ₁ : ℤ)) = (-(Δ₂ : ℤ)) := hd₁.symm.trans hd₂
      exact hne (by omega)
    · intro Δ hΔ
      refine (finite_symCubicFundSet N).subset fun v hv ↦ ?_
      rw [hpart N]
      exact Set.mem_biUnion hΔ hv
  let err (Δ : ℕ) : ℝ := (T Δ : ℝ) - ((fib Δ).ncard : ℝ) - 1
  have herr_zero : ∀ {Δ : ℕ}, 4 < Δ → Int.IsFundamentalDiscr (-(Δ : ℤ)) → err Δ = 0 := by
    intro Δ hΔ4 hfund
    have hΔne : Δ ≠ 0 := by omega
    let _ : NeZero Δ := ⟨hΔne⟩
    have hT_eq : T Δ =
        Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)) // c ^ 3 = 1} := by
      dsimp only [T]
      rw [dite_eq_right hΔne]
    have hT_pos : 1 ≤ T Δ := by
      rw [hT_eq]
      exact @Nat.card_pos _ ⟨⟨1, one_pow 3⟩⟩ _
    have hbij := (card_symCubic_pos_eq_classGroupThreeTorsion_sub_one hΔ4 hfund).2
    have hfib_eq : (fib Δ).ncard = T Δ - 1 := by simpa only [fib, hT_eq] using hbij
    have hadd : (fib Δ).ncard + 1 = T Δ := by omega
    have hcast : ((fib Δ).ncard : ℝ) + 1 = (T Δ : ℝ) := by exact_mod_cast hadd
    dsimp only [err]
    linarith
  let C₀ : ℝ := ∑ Δ ∈ Finset.Icc 1 4, |err Δ|
  have hC0_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have herr_sum_le : ∀ N : ℕ, |∑ Δ ∈ F N, err Δ| ≤ C₀ := by
    intro N
    have hfilt : ∑ Δ ∈ F N, err Δ = ∑ Δ ∈ (F N).filter (· ≤ 4), err Δ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun Δ hΔ hnot ↦ ?_
      have hΔ4 : 4 < Δ := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨hΔ, by omega⟩)
      exact herr_zero hΔ4 (Finset.mem_filter.mp hΔ).2
    rw [hfilt]
    calc |∑ Δ ∈ (F N).filter (· ≤ 4), err Δ|
        ≤ ∑ Δ ∈ (F N).filter (· ≤ 4), |err Δ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ Δ ∈ Finset.Icc 1 4, |err Δ| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
          intro Δ hΔ
          rw [Finset.mem_filter] at hΔ
          have h0 : 0 < Δ := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hΔ.1).1).1
          exact Finset.mem_Icc.mpr ⟨by omega, hΔ.2⟩
  have hF_atTop : Tendsto (fun N : ℕ ↦ ((F N).card : ℝ)) atTop atTop := by
    have hlim : Tendsto (fun N : ℕ ↦ ((F N).card : ℝ) / (N : ℝ)) atTop (nhds (3 / Real.pi ^ 2)) :=
      tendsto_negFundDiscrCount_div
    have hpos : (0 : ℝ) < 1 / Real.pi ^ 2 := by positivity
    have hev : ∀ᶠ N : ℕ in atTop, 1 / Real.pi ^ 2 < ((F N).card : ℝ) / (N : ℝ) :=
      hlim.eventually (Ioi_mem_nhds (by
        have : (0 : ℝ) < Real.pi ^ 2 := by positivity
        exact div_lt_div_of_pos_right (by norm_num) this))
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max (max 1 N₁) (Nat.ceil (B * Real.pi ^ 2) + 1), fun N hN ↦ ?_⟩
    have hNpos : 0 < N :=
      lt_of_lt_of_le Nat.one_pos ((le_max_left 1 N₁).trans ((le_max_left _ _).trans hN))
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hlow := hN₁ N ((le_max_right 1 N₁).trans ((le_max_left _ _).trans hN))
    have hmul : (1 / Real.pi ^ 2) * (N : ℝ) ≤ ((F N).card : ℝ) :=
      ((lt_div_iff₀ hNR).mp hlow).le
    have hB : B * Real.pi ^ 2 ≤ (N : ℝ) := by
      have hc : B * Real.pi ^ 2 ≤ (Nat.ceil (B * Real.pi ^ 2) : ℝ) := Nat.le_ceil _
      have hge : (Nat.ceil (B * Real.pi ^ 2) + 1 : ℕ) ≤ N := (le_max_right _ _).trans hN
      have hgeR : (Nat.ceil (B * Real.pi ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hge
      linarith
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
    calc B = (1 / Real.pi ^ 2) * (B * Real.pi ^ 2) := by field_simp [hpi2.ne']
      _ ≤ (1 / Real.pi ^ 2) * (N : ℝ) := mul_le_mul_of_nonneg_left hB hpos.le
      _ ≤ ((F N).card : ℝ) := hmul
  have herr_tendsto : Tendsto (fun N : ℕ ↦ (∑ Δ ∈ F N, err Δ) / ((F N).card : ℝ))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ C₀ / ((F N).card : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hF_atTop
    have hneg0 : Tendsto (fun N : ℕ ↦ -(C₀ / ((F N).card : ℝ))) atTop (nhds 0) := by
      simpa using h0.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg0 h0 ?_ ?_
    · filter_upwards [hF_atTop.eventually_gt_atTop 0] with N hFpos
      have hbd := neg_le_of_abs_le (herr_sum_le N)
      have := div_le_div_of_nonneg_right hbd hFpos.le
      rwa [neg_div] at this
    · filter_upwards [hF_atTop.eventually_gt_atTop 0] with N hFpos
      exact div_le_div_of_nonneg_right (le_of_abs_le (herr_sum_le N)) hFpos.le
  have hratio : Tendsto
      (fun N : ℕ ↦ (((symCubicFundSet N).ncard : ℝ) / (N : ℝ)) / (((F N).card : ℝ) / (N : ℝ)))
      atTop (nhds 1) := by
    have hpi : (3 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    have hdiv := tendsto_symCubicFundSet_div.div tendsto_negFundDiscrCount_div hpi
    rwa [div_self hpi] at hdiv
  have htot := (hratio.add (tendsto_const_nhds (x := (1 : ℝ)))).add herr_tendsto
  have htwo : (1 : ℝ) + 1 + 0 = 2 := by norm_num
  rw [htwo] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hF_atTop.eventually_gt_atTop 0] with N hN1 hFpos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ Δ ∈ F N, (T Δ : ℝ) =
      ((symCubicFundSet N).ncard : ℝ) + ((F N).card : ℝ) + ∑ Δ ∈ F N, err Δ := by
    have hcast : ((symCubicFundSet N).ncard : ℝ) = ∑ Δ ∈ F N, ((fib Δ).ncard : ℝ) := by
      rw [hsum_fib N, Nat.cast_sum]
    have hcard : ((F N).card : ℝ) = ∑ _Δ ∈ F N, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcast, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Δ _ ↦ ?_
    dsimp only [err]; ring
  change (((symCubicFundSet N).ncard : ℝ) / (N : ℝ)) / (((F N).card : ℝ) / (N : ℝ)) + 1 +
      (∑ Δ ∈ F N, err Δ) / ((F N).card : ℝ) =
    (∑ Δ ∈ F N, (T Δ : ℝ)) / ((F N).card : ℝ)
  rw [hsum_eq]
  field_simp [hNR.ne', hFpos.ne']

end TauCeti.DavenportHeilbronn
