module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.HypersurfaceGrading
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.WeightedHomogenization
public import Mathlib.RingTheory.HahnSeries.Summable

import Mathlib.RingTheory.Localization.FractionRing

/-!
# Hahn-Series Filtration and Associated Graded Homogenization

This module constructs the injective `HahnSeries ℤ L₀` embedding of the fibered linear hypersurface
quotient `FiberQuot Q d b f ε`, the resulting `ℤ`-indexed filtration `fiberFilt`, the leading
symbol map `fiberGr` into `GradedFiberQuot Q d (b.eval 0) f`, and the packaged homogenization
theorem `exists_homogenized_LFI_fiberQuot`.

## Main declarations
- `MvPolynomial.fiberHahnHom`, `MvPolynomial.fiberQuotHahnHom`,
  `MvPolynomial.fiberQuotHahnHom_injective`: injective `HahnSeries` embedding of `FiberQuot`.
- `MvPolynomial.fiberQuotHahnHom_gradedComp`, `MvPolynomial.fiberFilt`:
  characterization of `gradedComp` and the `HahnSeries`-order filtration on `FiberQuot`.
- `MvPolynomial.exists_lift_weight_le`, `MvPolynomial.dvd_of_mem_fiberFilt_neg_one`,
  `MvPolynomial.fiberGr`, `MvPolynomial.fiberQuotHahnHom_fiberGr`,
  `MvPolynomial.exists_homogenized_LFI_fiberQuot`, `MvPolynomial.exists_deg_fiberFilt_of_ne_zero`:
  filtration lifting, `x`-divisibility, leading symbol, and LFI homogenization.
-/

@[expose] public section

namespace MvPolynomial

open PaperLib.MvPolynomial
open Algebra HigherDerivation

/-! ### 1. Hahn-series arithmetic helpers -/

section HahnHelpers

private lemma hahn_single_one_pow (L : Type*) [Field L] (n : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : L)) ^ n = HahnSeries.single (n : ℤ) 1 := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, ← HahnSeries.C_apply, map_one]
  | succ n ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]

private lemma hahn_orderTop_div_ge {L : Type*} [Field L] {a b : HahnSeries ℤ L} {m n : ℤ}
    (hm : (m : WithTop ℤ) ≤ a.orderTop) (hb : b.orderTop = (n : WithTop ℤ)) :
    ((m - n : ℤ) : WithTop ℤ) ≤ (a * b⁻¹).orderTop := by
  have hb0 : b ≠ 0 := HahnSeries.orderTop_ne_top.mp (by rw [hb]; exact WithTop.coe_ne_top)
  have hmul1 : b.orderTop + b⁻¹.orderTop = (0 : WithTop ℤ) := by
    rw [← HahnSeries.orderTop_mul, mul_inv_cancel₀ hb0, HahnSeries.orderTop_one]
  have hbinv_ne : b⁻¹.orderTop ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hmul1
    exact WithTop.top_ne_coe hmul1
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hbinv_ne
  rw [hb, ← hk, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hmul1
  have hkeq : k = -n := by omega
  have hge : (m : WithTop ℤ) + ((-n : ℤ) : WithTop ℤ) ≤ a.orderTop + b⁻¹.orderTop :=
    add_le_add hm (by rw [← hk, hkeq])
  rw [← WithTop.coe_add, ← sub_eq_add_neg] at hge
  exact hge.trans HahnSeries.orderTop_add_le_mul

private lemma hahn_orderTop_sub_single_gt {L : Type*} [Field L] {x : HahnSeries ℤ L} {k : ℤ}
    (hx : (k : WithTop ℤ) ≤ x.orderTop) :
    ((k + 1 : ℤ) : WithTop ℤ) ≤ (x - HahnSeries.single k (x.coeff k)).orderTop := by
  by_cases h0 : x - HahnSeries.single k (x.coeff k) = 0
  · rw [h0, HahnSeries.orderTop_zero]; exact le_top
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr h0)
    have hcn : (x - HahnSeries.single k (x.coeff k)).coeff n ≠ 0 :=
      HahnSeries.coeff_orderTop_ne hn.symm
    have hgt : k < n := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h1 : x.coeff n = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hlt).trans_le hx)
        have h2 : (HahnSeries.single k (x.coeff k)).coeff n = 0 :=
          HahnSeries.coeff_single_of_ne (ne_of_lt hlt)
        rw [HahnSeries.coeff_sub, h1, h2, sub_zero] at hcn
        exact hcn rfl
      · subst heq
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self] at hcn
        exact hcn rfl
    rw [← hn, WithTop.coe_le_coe]
    omega

private lemma hahn_coeff_mul_of_orderTop_ge {L : Type*} [Field L] {x y : HahnSeries ℤ L} {k l : ℤ}
    (hx : (k : WithTop ℤ) ≤ x.orderTop) (hy : (l : WithTop ℤ) ≤ y.orderTop) :
    (x * y).coeff (k + l) = x.coeff k * y.coeff l := by
  let x₁ : HahnSeries ℤ L := HahnSeries.single k (x.coeff k)
  let x' : HahnSeries ℤ L := x - x₁
  let y₁ : HahnSeries ℤ L := HahnSeries.single l (y.coeff l)
  let y' : HahnSeries ℤ L := y - y₁
  have hx' : ((k + 1 : ℤ) : WithTop ℤ) ≤ x'.orderTop := hahn_orderTop_sub_single_gt hx
  have hy' : ((l + 1 : ℤ) : WithTop ℤ) ≤ y'.orderTop := hahn_orderTop_sub_single_gt hy
  have hx₁ : (k : WithTop ℤ) ≤ x₁.orderTop := HahnSeries.orderTop_single_le
  have hy₁ : (l : WithTop ℤ) ≤ y₁.orderTop := HahnSeries.orderTop_single_le
  have hxy : x * y = x₁ * y₁ + (x₁ * y' + x' * y₁ + x' * y') := by
    dsimp only [x', y']; ring
  have h1 : (x₁ * y').coeff (k + l) = 0 := by
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    have hle : ((k + (l + 1) : ℤ) : WithTop ℤ) ≤ (x₁ * y').orderTop := by
      rw [WithTop.coe_add]
      exact (add_le_add hx₁ hy').trans HahnSeries.orderTop_add_le_mul
    exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le hle
  have h2 : (x' * y₁).coeff (k + l) = 0 := by
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    have hle : (((k + 1) + l : ℤ) : WithTop ℤ) ≤ (x' * y₁).orderTop := by
      rw [WithTop.coe_add]
      exact (add_le_add hx' hy₁).trans HahnSeries.orderTop_add_le_mul
    exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le hle
  have h3 : (x' * y').coeff (k + l) = 0 := by
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    have hle : (((k + 1) + (l + 1) : ℤ) : WithTop ℤ) ≤ (x' * y').orderTop := by
      rw [WithTop.coe_add]
      exact (add_le_add hx' hy').trans HahnSeries.orderTop_add_le_mul
    exact (WithTop.coe_lt_coe.mpr (by omega)).trans_le hle
  rw [hxy, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add, h1, h2, h3,
    add_zero, add_zero, add_zero]
  dsimp only [x₁, y₁]
  rw [HahnSeries.single_mul_single, HahnSeries.coeff_single_same]

private lemma hahn_aeval_single_eq_sum {K L : Type*} [Field K] [Field L] [Algebra K L]
    (b : Polynomial K) :
    Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L)) b =
      ∑ i ∈ Finset.range (b.natDegree + 1),
        HahnSeries.single (i : ℤ) (algebraMap K L (b.coeff i)) := by
  conv_lhs => rw [b.as_sum_range]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, hahn_single_one_pow, HahnSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

private lemma hahn_aeval_single_coeff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (b : Polynomial K) (n : ℤ) :
    (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L)) b).coeff n =
      if 0 ≤ n then algebraMap K L (b.coeff n.toNat) else 0 := by
  rw [hahn_aeval_single_eq_sum, HahnSeries.coeff_sum]
  split_ifs with hn
  · by_cases hlt : n.toNat < b.natDegree + 1
    · rw [Finset.sum_eq_single n.toNat]
      · have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
        rw [hcast, HahnSeries.coeff_single_same]
      · intro i _ hine
        apply HahnSeries.coeff_single_of_ne
        intro heq
        exact hine (by omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have hzero : b.coeff n.toNat = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, map_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact HahnSeries.coeff_single_of_ne (by omega)
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact HahnSeries.coeff_single_of_ne (by omega)

private lemma hahn_aeval_single_unit {K L : Type*} [Field K] [Field L] [Algebra K L]
    (b : Polynomial K) (hb0 : b.eval 0 ≠ 0) :
    (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L)) b).orderTop = (0 : WithTop ℤ) ∧
      ((1 : ℤ) : WithTop ℤ) ≤
        (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L)) b -
          HahnSeries.C (algebraMap K L (b.eval 0))).orderTop := by
  let B := Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L)) b
  have hc0 : B.coeff 0 = algebraMap K L (b.eval 0) := by
    dsimp only [B]
    rw [hahn_aeval_single_coeff]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have hc0_ne : B.coeff 0 ≠ 0 := by
    rw [hc0]
    exact fun h0 ↦ hb0 ((algebraMap K L).injective (h0.trans (map_zero _).symm))
  have hge0 : (0 : WithTop ℤ) ≤ B.orderTop := by
    by_cases h0 : B = 0
    · rw [h0, HahnSeries.orderTop_zero]; exact le_top
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr h0)
      have hcn := HahnSeries.coeff_orderTop_ne hn.symm
      have hn0 : 0 ≤ n := by
        by_contra hneg
        have : B.coeff n = 0 := by
          dsimp only [B]; rw [hahn_aeval_single_coeff]; simp [hneg]
        exact hcn this
      rw [← hn]; exact WithTop.coe_le_coe.mpr hn0
  have hle0 : B.orderTop ≤ (0 : WithTop ℤ) := HahnSeries.orderTop_le_of_coeff_ne_zero hc0_ne
  refine ⟨le_antisymm hle0 hge0, ?_⟩
  have hsub := hahn_orderTop_sub_single_gt hge0
  rw [hc0, ← HahnSeries.C_apply] at hsub
  simpa using hsub

private lemma hahn_orderTop_sum_ge {L : Type*} [Field L] {ι : Type*} (s : Finset ι)
    (g : ι → HahnSeries ℤ L) (k : ℤ)
    (h : ∀ i ∈ s, (k : WithTop ℤ) ≤ (g i).orderTop) :
    (k : WithTop ℤ) ≤ (∑ i ∈ s, g i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact le_top
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
    exact le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end HahnHelpers

/-! ### 2. Injective Hahn-series embedding of `FiberQuot` -/

section HahnEmbedding

variable {K : Type*} [Field K] {σ : Type*}

private lemma sumMapSomeId_inj :
    Function.Injective (Sum.map (Option.some : σ → Option σ) (id : Fin 2 → Fin 2)) :=
  Sum.map_injective.mpr ⟨Option.some_injective σ, Function.injective_id⟩

private noncomputable def dropNone (m : (Option σ ⊕ Fin 2) →₀ ℕ) : (σ ⊕ Fin 2) →₀ ℕ :=
  m.comapDomain (Sum.map Option.some id) sumMapSomeId_inj.injOn

private lemma dropNone_zero : dropNone (0 : (Option σ ⊕ Fin 2) →₀ ℕ) = 0 := by
  ext v; simp [dropNone]

private lemma dropNone_add (m₁ m₂ : (Option σ ⊕ Fin 2) →₀ ℕ) :
    dropNone (m₁ + m₂) = dropNone m₁ + dropNone m₂ := by
  ext v; simp [dropNone]

private lemma dropNone_single_none (n : ℕ) :
    dropNone (Finsupp.single (Sum.inl none : Option σ ⊕ Fin 2) n) = 0 := by
  classical
  ext v
  rcases v with i | j <;> simp [dropNone]

private lemma dropNone_single_some (i : σ) (n : ℕ) :
    dropNone (Finsupp.single (Sum.inl (some i) : Option σ ⊕ Fin 2) n) =
      Finsupp.single (Sum.inl i) n := by
  classical
  ext v
  rcases v with i' | j
  · by_cases h : i = i' <;> simp [dropNone, h]
  · simp [dropNone]

private lemma dropNone_single_inr (j : Fin 2) (n : ℕ) :
    dropNone (Finsupp.single (Sum.inr j : Option σ ⊕ Fin 2) n) =
      Finsupp.single (Sum.inr j) n := by
  classical
  ext v
  rcases v with i | j'
  · simp [dropNone]
  · by_cases h : j = j' <;> simp [dropNone, h]

private lemma ext_of_none_eq_of_dropNone_eq {m₁ m₂ : (Option σ ⊕ Fin 2) →₀ ℕ}
    (hnone : m₁ (Sum.inl none) = m₂ (Sum.inl none)) (hdrop : dropNone m₁ = dropNone m₂) :
    m₁ = m₂ := by
  ext v
  rcases v with ⟨_ | i⟩ | j
  · exact hnone
  · exact congr_arg (fun f : (σ ⊕ Fin 2) →₀ ℕ ↦ f (Sum.inl i)) hdrop
  · exact congr_arg (fun f : (σ ⊕ Fin 2) →₀ ℕ ↦ f (Sum.inr j)) hdrop

/-- `K`-algebra embedding of `K[x, X_σ, Z_0, Z_1]` into `HahnSeries ℤ (FractionRing K[X_σ, Z])`
sending `x ↦ single 1 1` and other variables to constant Hahn series. -/
noncomputable def baseExtToHahn :
    MvPolynomial (Option σ ⊕ Fin 2) K →ₐ[K]
      HahnSeries ℤ (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) :=
  let R₀ := MvPolynomial (σ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  aeval (fun v : Option σ ⊕ Fin 2 ↦
    match v with
    | Sum.inl none => HahnSeries.single (1 : ℤ) (1 : L₀)
    | Sum.inl (some i) => HahnSeries.C (algebraMap R₀ L₀ (X (Sum.inl i)))
    | Sum.inr j => HahnSeries.C (algebraMap R₀ L₀ (X (Sum.inr j))))

private lemma baseExtToHahn_monomial (m : (Option σ ⊕ Fin 2) →₀ ℕ) (c : K) :
    baseExtToHahn (K := K) (σ := σ) (monomial m c) =
      HahnSeries.single (m (Sum.inl none) : ℤ)
        (algebraMap (MvPolynomial (σ ⊕ Fin 2) K)
          (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) (monomial (dropNone m) c)) := by
  classical
  let R₀ := MvPolynomial (σ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  induction m using Finsupp.induction with
  | zero =>
    rw [monomial_zero', dropNone_zero, monomial_zero', Finsupp.zero_apply, Nat.cast_zero,
      C_eq_algebraMap, C_eq_algebraMap, AlgHom.commutes, HahnSeries.algebraMap_apply,
      HahnSeries.C_apply, ← IsScalarTower.algebraMap_apply K R₀ L₀]
  | single_add v n m' hv hn ih =>
    have hsplit : monomial (Finsupp.single v n + m') c = X v ^ n * monomial m' c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hsplit, map_mul, map_pow, ih, dropNone_add]
    rcases v with ⟨_ | i⟩ | j
    · simp only [baseExtToHahn, aeval_X, hahn_single_one_pow, HahnSeries.single_mul_single,
        one_mul, dropNone_single_none, zero_add, Finsupp.add_apply, Finsupp.single_eq_same,
        Nat.cast_add]
    · simp only [baseExtToHahn, aeval_X, ← map_pow]
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, dropNone_single_some]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
        zero_add, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    · simp only [baseExtToHahn, aeval_X, ← map_pow]
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, dropNone_single_inr]
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add,
        ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

/-- `baseExtToHahn` is injective. -/
theorem baseExtToHahn_injective :
    Function.Injective (baseExtToHahn (K := K) (σ := σ)) := by
  classical
  let R₀ := MvPolynomial (σ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m₀
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  let k : ℕ := m₀ (Sum.inl none)
  have hck : (baseExtToHahn p).coeff (k : ℤ) = 0 := by rw [hp]; rfl
  have hsum_coeff : (baseExtToHahn p).coeff (k : ℤ) =
      algebraMap R₀ L₀
        (∑ m ∈ p.support.filter (fun m ↦ m (Sum.inl none) = k),
          monomial (dropNone m) (p.coeff m)) := by
    conv_lhs => rw [p.as_sum, map_sum, HahnSeries.coeff_sum]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [baseExtToHahn_monomial, HahnSeries.coeff_single]
    split_ifs with h1 h2
    · rfl
    · exact absurd (Int.ofNat.inj h1).symm h2
    · exact absurd (by omega) h1
    · rfl
  rw [hsum_coeff] at hck
  have hpoly0 : (∑ m ∈ p.support.filter (fun m ↦ m (Sum.inl none) = k),
      monomial (dropNone m) (p.coeff m) : R₀) = 0 :=
    IsFractionRing.injective R₀ L₀ (hck.trans (map_zero _).symm)
  have hcm0 := congr_arg (fun q : R₀ ↦ q.coeff (dropNone m₀)) hpoly0
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcm0
  by_cases hm₀ : m₀ ∈ p.support
  · rw [Finset.sum_eq_single m₀] at hcm0
    · rw [coeff_monomial] at hcm0; simpa using hcm0
    · intro m hm hmne
      rw [Finset.mem_filter] at hm
      rw [coeff_monomial]
      have hne : dropNone m ≠ dropNone m₀ := fun hdrop ↦
        hmne (ext_of_none_eq_of_dropNone_eq hm.2 hdrop)
      simp [hne]
    · intro hnot
      have hmem : m₀ ∈ p.support.filter (fun m ↦ m (Sum.inl none) = k) :=
        Finset.mem_filter.mpr ⟨hm₀, rfl⟩
      exact absurd hmem hnot
  · exact notMem_support_iff.mp hm₀

/-- Extension of `baseExtToHahn` to the fraction field `FractionRing K[x, X_σ, Z]`. -/
noncomputable def fracExtToHahn :
    FractionRing (MvPolynomial (Option σ ⊕ Fin 2) K) →ₐ[K]
      HahnSeries ℤ (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) :=
  IsFractionRing.liftAlgHom (g := baseExtToHahn (K := K) (σ := σ)) baseExtToHahn_injective

/-- `K`-algebra hom from `K[x, X_σ, Y, Z]` into `HahnSeries ℤ L₀` realizing the fibered
linear hypersurface `fiberPoly Q d b f ε`. -/
noncomputable def fiberHahnHom (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K →ₐ[K]
      HahnSeries ℤ (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) :=
  fracExtToHahn.comp (linearHypersurfaceFracHom (fiberCoeff Q d b) f (C ε * X none))

/-- Kernel of `fiberHahnHom Q d b f ε` equals `Ideal.span {fiberPoly Q d b f ε}`. -/
theorem ker_fiberHahnHom {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) :
    RingHom.ker (fiberHahnHom Q d b f ε).toRingHom =
      Ideal.span {fiberPoly Q d b f ε} := by
  have hinj : Function.Injective (fracExtToHahn (K := K) (σ := σ)) :=
    (fracExtToHahn (K := K) (σ := σ)).toRingHom.injective
  ext H
  rw [RingHom.mem_ker]
  change fracExtToHahn (linearHypersurfaceFracHom (fiberCoeff Q d b) f (C ε * X none) H) = 0 ↔ _
  rw [← map_zero (fracExtToHahn (K := K) (σ := σ)), hinj.eq_iff]
  rw [← RingHom.mem_ker, fiberPoly_def]
  exact SetLike.ext_iff.mp
    (ker_linearHypersurfaceFracHom (fiberCoeff_ne_zero hQ d hb0)
      (exists_mem_support_ne_zero_of_irreducible hf) (C ε * X none)) H

/-- `fiberHahnHom` annihilates the defining polynomial `fiberPoly Q d b f ε`. -/
theorem fiberHahnHom_self {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) (f : MvPolynomial (Fin 2) K) (ε : K) :
    fiberHahnHom Q d b f ε (fiberPoly Q d b f ε) = 0 := by
  rw [fiberHahnHom, AlgHom.comp_apply, fiberPoly_def,
    linearHypersurfaceFracHom_self (fiberCoeff_ne_zero hQ d hb0) f (C ε * X none), map_zero]

/-- Injective `K`-algebra embedding of `FiberQuot Q d b f ε` into `HahnSeries ℤ L₀`. -/
noncomputable def fiberQuotHahnHom (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) (hQ : Q ≠ 0) (hb0 : b.eval 0 ≠ 0) :
    FiberQuot Q d b f ε →ₐ[K] HahnSeries ℤ (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) :=
  Ideal.Quotient.liftₐ (Ideal.span {fiberPoly Q d b f ε}) (fiberHahnHom Q d b f ε) fun H hH ↦ by
    rcases Ideal.mem_span_singleton.mp hH with ⟨q, rfl⟩
    rw [map_mul, fiberHahnHom_self hQ d hb0 f ε, zero_mul]

/-- Action of `fiberQuotHahnHom` on a quotient class. -/
@[simp]
theorem fiberQuotHahnHom_mk (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) (hQ : Q ≠ 0) (hb0 : b.eval 0 ≠ 0)
    (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :
    fiberQuotHahnHom Q d b f ε hQ hb0 (Ideal.Quotient.mk _ H) = fiberHahnHom Q d b f ε H := rfl

/-- `fiberQuotHahnHom` is injective whenever `Q ≠ 0`, `b.eval 0 ≠ 0`, and `Irreducible f`. -/
theorem fiberQuotHahnHom_injective {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) :
    Function.Injective (fiberQuotHahnHom Q d b f ε hQ hb0) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [fiberQuotHahnHom_mk] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_fiberHahnHom hQ d hb0 hf ε]
  exact ha

/-! ### 3. Explicit generator images, order bounds, and comparison with the graded ring -/

private lemma fracExtToHahn_algebraMap (p : MvPolynomial (Option σ ⊕ Fin 2) K) :
    fracExtToHahn (K := K) (σ := σ) (algebraMap (MvPolynomial (Option σ ⊕ Fin 2) K) _ p) =
      baseExtToHahn p :=
  IsFractionRing.lift_algebraMap (g := (baseExtToHahn (K := K) (σ := σ)).toRingHom)
    baseExtToHahn_injective p

private lemma baseExtToHahn_rename_inl_some (q : MvPolynomial σ K) :
    baseExtToHahn (K := K) (σ := σ) (rename (Sum.inl ∘ Option.some) q) =
      HahnSeries.C (algebraMap (MvPolynomial (σ ⊕ Fin 2) K)
        (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) (rename Sum.inl q)) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, C_eq_algebraMap, C_eq_algebraMap, AlgHom.commutes,
      HahnSeries.algebraMap_apply, ← IsScalarTower.algebraMap_apply K (MvPolynomial (σ ⊕ Fin 2) K)]
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, rename_X, ih, Function.comp_apply]
    simp only [baseExtToHahn, aeval_X]

private lemma baseExtToHahn_rename_inr (g : MvPolynomial (Fin 2) K) :
    baseExtToHahn (K := K) (σ := σ) (rename Sum.inr g) =
      HahnSeries.C (algebraMap (MvPolynomial (σ ⊕ Fin 2) K)
        (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) (rename Sum.inr g)) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, C_eq_algebraMap, C_eq_algebraMap, AlgHom.commutes,
      HahnSeries.algebraMap_apply, ← IsScalarTower.algebraMap_apply K (MvPolynomial (σ ⊕ Fin 2) K)]
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p j ih =>
    simp only [map_mul, rename_X, ih]
    simp only [baseExtToHahn, aeval_X]

private lemma fiberHahnHom_X_none (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    fiberHahnHom Q d b f ε (X (Sum.inl none)) = HahnSeries.single (1 : ℤ) 1 := by
  change fracExtToHahn (aeval _ (X (Sum.inl none))) = _
  simp only [aeval_X, Sum.elim_inl, fracExtToHahn_algebraMap, baseExtToHahn]

private lemma fiberHahnHom_X_some (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) (i : σ) :
    fiberHahnHom Q d b f ε (X (Sum.inl (some i))) =
      HahnSeries.C (algebraMap (MvPolynomial (σ ⊕ Fin 2) K)
        (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) (X (Sum.inl i))) := by
  change fracExtToHahn (aeval _ (X (Sum.inl (some i)))) = _
  simp only [aeval_X, Sum.elim_inl, fracExtToHahn_algebraMap, baseExtToHahn]

private lemma fiberHahnHom_X_Z (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) (j : Fin 2) :
    fiberHahnHom Q d b f ε (X (Sum.inr (Sum.inr j))) =
      HahnSeries.C (algebraMap (MvPolynomial (σ ⊕ Fin 2) K)
        (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) (X (Sum.inr j))) := by
  change fracExtToHahn (aeval _ (X (Sum.inr (Sum.inr j)))) = _
  simp only [aeval_X, Sum.elim_inr, fracExtToHahn_algebraMap, baseExtToHahn]

private lemma fiberHahnHom_X_Y (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    let R₀ := MvPolynomial (σ ⊕ Fin 2) K
    let L₀ := FractionRing R₀
    fiberHahnHom Q d b f ε (X (Sum.inr (Sum.inl ()))) =
      -(HahnSeries.C (algebraMap R₀ L₀ (rename Sum.inr f)) +
          HahnSeries.C (algebraMap K L₀ ε) * HahnSeries.single (1 : ℤ) 1) *
        (HahnSeries.C (algebraMap R₀ L₀ (rename Sum.inl Q)) *
          HahnSeries.single (d : ℤ) 1 *
          Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L₀)) b)⁻¹ := by
  let R₀ := MvPolynomial (σ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  dsimp only
  change fracExtToHahn (aeval _ (X (Sum.inr (Sum.inl ())))) = _
  simp only [aeval_X, Sum.elim_inr, Sum.elim_inl, div_eq_mul_inv, map_mul, map_neg, map_inv₀,
    fracExtToHahn_algebraMap, map_add, fiberCoeff_def, map_pow, rename_X, rename_C,
    rename_rename]
  have h1 : baseExtToHahn (K := K) (σ := σ) (X (Sum.inl none)) = HahnSeries.single (1 : ℤ) 1 := by
    simp [baseExtToHahn]
  have h2 : baseExtToHahn (K := K) (σ := σ) (C ε) = HahnSeries.C (algebraMap K L₀ ε) := by
    rw [C_eq_algebraMap, AlgHom.commutes, HahnSeries.algebraMap_apply]
  have h3 : baseExtToHahn (K := K) (σ := σ)
      (rename Sum.inl (Polynomial.aeval (X none) b)) =
      Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L₀)) b := by
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, rename_X, h1]
  rw [baseExtToHahn_rename_inr, baseExtToHahn_rename_inl_some, h1, h2, h3, hahn_single_one_pow]

/-- On a weight-`k` homogeneous polynomial `H`, the graded Hahn-series embedding `φ_B H` is a
single term at order `-k`. -/
theorem fiberHahnHom_graded_hom {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {c : K} (hc : c ≠ 0)
    (f : MvPolynomial (Fin 2) K) (k : ℤ) {H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K}
    (hH : fiberCompS d k H = H) :
    fiberHahnHom Q d (Polynomial.C c) f 0 H =
      HahnSeries.single (-k) ((fiberHahnHom Q d (Polynomial.C c) f 0 H).coeff (-k)) := by
  classical
  let R₀ := MvPolynomial (σ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  let φB := fiberHahnHom Q d (Polynomial.C c) f 0
  have hY : ∃ y₀ : L₀, φB (X (Sum.inr (Sum.inl ()))) = HahnSeries.single (-(d : ℤ)) y₀ := by
    refine ⟨-(algebraMap R₀ L₀ (rename Sum.inr f)) *
      (algebraMap R₀ L₀ (rename Sum.inl Q) * algebraMap K L₀ c)⁻¹, ?_⟩
    dsimp only [φB]
    rw [fiberHahnHom_X_Y, map_zero, map_zero, zero_mul, add_zero, Polynomial.aeval_C,
      HahnSeries.algebraMap_apply]
    have hmul : HahnSeries.C (algebraMap R₀ L₀ (rename Sum.inl Q)) * HahnSeries.single (d : ℤ) 1 *
        HahnSeries.C (algebraMap K L₀ c) =
        HahnSeries.single (d : ℤ) (algebraMap R₀ L₀ (rename Sum.inl Q) * algebraMap K L₀ c) := by
      rw [HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.single_mul_single,
        HahnSeries.single_mul_single, zero_add, add_zero, mul_one]
    rw [hmul]
    have hden_ne : algebraMap R₀ L₀ (rename Sum.inl Q) * algebraMap K L₀ c ≠ 0 := by
      refine mul_ne_zero ?_ (fun h0 ↦ hc ((algebraMap K L₀).injective (h0.trans (map_zero _).symm)))
      intro h0
      exact hQ (rename_injective Sum.inl Sum.inl_injective
        ((IsFractionRing.injective R₀ L₀ (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
    have hinv : (HahnSeries.single (d : ℤ)
        (algebraMap R₀ L₀ (rename Sum.inl Q) * algebraMap K L₀ c))⁻¹ =
        HahnSeries.single (-(d : ℤ))
          (algebraMap R₀ L₀ (rename Sum.inl Q) * algebraMap K L₀ c)⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hden_ne,
        ← HahnSeries.C_apply, map_one]
    rw [hinv, ← map_neg, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
  have hvar : ∀ v : Option σ ⊕ Unit ⊕ Fin 2,
      ∃ r : L₀, φB (X v) = HahnSeries.single (-fiberVarWeight d v) r := by
    intro v
    rcases v with ⟨_ | i⟩ | ⟨u | j⟩
    · refine ⟨1, ?_⟩; simp [φB, fiberHahnHom_X_none]
    · refine ⟨algebraMap R₀ L₀ (X (Sum.inl i)), ?_⟩
      simp [φB, R₀, L₀, fiberHahnHom_X_some, HahnSeries.C_apply]
    · cases u; simpa [fiberVarWeight_Y] using hY
    · refine ⟨algebraMap R₀ L₀ (X (Sum.inr j)), ?_⟩
      simp [φB, R₀, L₀, fiberHahnHom_X_Z, HahnSeries.C_apply]
  have hmono : ∀ (m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ) (a : K),
      ∃ r : L₀, φB (monomial m a) = HahnSeries.single (-fiberMonoWeight d m) r := by
    intro m a
    induction m using Finsupp.induction with
    | zero =>
      refine ⟨algebraMap K L₀ a, ?_⟩
      rw [monomial_zero', fiberMonoWeight_zero, neg_zero, C_eq_algebraMap, AlgHom.commutes,
        HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    | single_add v n m' hv hn ih =>
      have hsplit : monomial (Finsupp.single v n + m') a = X v ^ n * monomial m' a := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      obtain ⟨r₁, hr₁⟩ := hvar v
      obtain ⟨r₂, hr₂⟩ := ih
      have hpow : φB (X v) ^ n = HahnSeries.single ((n : ℤ) * (-fiberVarWeight d v)) (r₁ ^ n) := by
        rw [hr₁]
        clear hn hsplit
        induction n with
        | zero => simp [← HahnSeries.C_apply]
        | succ t iht =>
          rw [pow_succ, pow_succ, iht, HahnSeries.single_mul_single]
          have hidx : (t : ℤ) * (-fiberVarWeight d v) + -fiberVarWeight d v =
              ((t + 1 : ℕ) : ℤ) * (-fiberVarWeight d v) := by push_cast; ring
          rw [hidx]
      have hw : -fiberMonoWeight d (Finsupp.single v n + m') =
          (n : ℤ) * (-fiberVarWeight d v) + (-fiberMonoWeight d m') := by
        rw [fiberMonoWeight_add]
        have hsn : fiberMonoWeight d (Finsupp.single v n) = (n : ℤ) * fiberVarWeight d v := by
          rw [← fiberMonoWeight_eq_sum]
          by_cases hn0 : n = 0
          · simp [hn0]
          · rw [Finsupp.support_single v hn0, Finset.sum_singleton, Finsupp.single_eq_same]
        rw [hsn]; ring
      refine ⟨r₁ ^ n * r₂, ?_⟩
      rw [hsplit, map_mul, map_pow, hpow, hr₂, HahnSeries.single_mul_single, hw]
  have hH_hom := (fiberCompS_eq_self_iff d k H).mp hH
  have hex : ∃ r : L₀, φB H = HahnSeries.single (-k) r := by
    rw [H.as_sum, map_sum]
    have hterm : ∀ m ∈ H.support,
        ∃ r : L₀, φB (monomial m (H.coeff m)) = HahnSeries.single (-k) r :=
      fun m hm ↦ by
        obtain ⟨r, hr⟩ := hmono m (H.coeff m)
        exact ⟨r, by rw [hr, hH_hom m hm]⟩
    choose r hr using hterm
    refine ⟨∑ m ∈ H.support.attach, r m.1 m.2, ?_⟩
    rw [← Finset.sum_attach H.support]
    have hsingle_sum : ∀ (t : Finset { x // x ∈ H.support }) (g : { x // x ∈ H.support } → L₀),
        ∑ m ∈ t, HahnSeries.single (-k) (g m) = HahnSeries.single (-k) (∑ m ∈ t, g m) := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, HahnSeries.single_add]
    rw [← hsingle_sum]
    exact Finset.sum_congr rfl fun m _ ↦ hr m.1 m.2
  obtain ⟨r, hr⟩ := hex
  rw [hr, HahnSeries.coeff_single_same]

/-- Characterization of `gradedComp` in `HahnSeries ℤ L₀`: `φ_B (gradedComp k b)` is the pure
degree-`(-k)` term of `φ_B b`. -/
theorem fiberQuotHahnHom_gradedComp {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {c : K}
    (hc : c ≠ 0) (f : MvPolynomial (Fin 2) K) (k : ℤ) (b : GradedFiberQuot Q d c f) :
    fiberQuotHahnHom Q d (Polynomial.C c) f 0 hQ (by simpa using hc) (gradedComp Q d c f k b) =
      HahnSeries.single (-k)
        ((fiberQuotHahnHom Q d (Polynomial.C c) f 0 hQ (by simpa using hc) b).coeff (-k)) := by
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [gradedComp_mk, fiberQuotHahnHom_mk, fiberQuotHahnHom_mk]
  obtain ⟨s, hs⟩ := fiberCompS_sum d H
  have hcoeff : (fiberHahnHom Q d (Polynomial.C c) f 0 H).coeff (-k) =
      (fiberHahnHom Q d (Polynomial.C c) f 0 (fiberCompS d k H)).coeff (-k) := by
    conv_lhs => rw [hs, map_sum, HahnSeries.coeff_sum]
    by_cases hks : k ∈ s
    · rw [Finset.sum_eq_single k]
      · intro l _ hlk
        rw [fiberHahnHom_graded_hom hQ d hc f l (fiberCompS_idem d l H)]
        exact HahnSeries.coeff_single_of_ne (by omega)
      · intro hnot; exact absurd hks hnot
    · have hk0 : fiberCompS d k H = 0 := by
        conv_lhs => rw [hs, map_sum]
        exact Finset.sum_eq_zero fun l hl ↦ fiberCompS_orth d k l H (fun h ↦ hks (h ▸ hl))
      rw [hk0, map_zero, HahnSeries.coeff_zero]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [fiberHahnHom_graded_hom hQ d hc f l (fiberCompS_idem d l H)]
      refine HahnSeries.coeff_single_of_ne fun heq ↦ ?_
      have hlk : l = k := by omega
      exact hks (hlk ▸ hl)
  rw [hcoeff]
  exact fiberHahnHom_graded_hom hQ d hc f k (fiberCompS_idem d k H)

/-- Order bound and graded-comparison bound for `fiberHahnHom` on polynomials of weight `≤ k`. -/
theorem fiberHahnHom_orderTop_and_sub {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {b : Polynomial K} (hb0 : b.eval 0 ≠ 0) (f : MvPolynomial (Fin 2) K) (ε : K)
    {k : ℤ} {H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K}
    (hH : ∀ m ∈ H.support, fiberMonoWeight d m ≤ k) :
    ((-k : ℤ) : WithTop ℤ) ≤ (fiberHahnHom Q d b f ε H).orderTop ∧
      ((-k + 1 : ℤ) : WithTop ℤ) ≤
        (fiberHahnHom Q d b f ε H - fiberHahnHom Q d (Polynomial.C (b.eval 0)) f 0 H).orderTop := by
  classical
  let R₀ := MvPolynomial (σ ⊕ Fin 2) K
  let L₀ := FractionRing R₀
  let c : K := b.eval 0
  let φA := fiberHahnHom Q d b f ε
  let φB := fiberHahnHom Q d (Polynomial.C c) f 0
  have hQ_ne : algebraMap R₀ L₀ (rename Sum.inl Q) ≠ 0 := by
    intro h0
    exact hQ (rename_injective Sum.inl Sum.inl_injective
      ((IsFractionRing.injective R₀ L₀ (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hc_ne : algebraMap K L₀ c ≠ 0 :=
    fun h0 ↦ hb0 ((algebraMap K L₀).injective (h0.trans (map_zero _).symm))
  have hBunit := hahn_aeval_single_unit (L := L₀) b hb0
  have hvar : ∀ v : Option σ ⊕ Unit ⊕ Fin 2,
      ((-fiberVarWeight d v : ℤ) : WithTop ℤ) ≤ (φA (X v)).orderTop ∧
      ((-fiberVarWeight d v : ℤ) : WithTop ℤ) ≤ (φB (X v)).orderTop ∧
      ((-fiberVarWeight d v + 1 : ℤ) : WithTop ℤ) ≤ (φA (X v) - φB (X v)).orderTop := by
    intro v
    rcases v with ⟨_ | i⟩ | ⟨⟨⟩ | j⟩
    · simp only [φA, φB, fiberVarWeight_none, fiberHahnHom_X_none, neg_neg, sub_self,
        HahnSeries.orderTop_zero, le_top, and_true, and_self]
      exact HahnSeries.orderTop_single_le
    · simp only [φA, φB, fiberVarWeight_some, fiberHahnHom_X_some, neg_zero, sub_self,
        HahnSeries.orderTop_zero, le_top, and_true, and_self, HahnSeries.C_apply]
      exact HahnSeries.orderTop_single_le
    · rw [fiberVarWeight_Y]
      let fC : HahnSeries ℤ L₀ := HahnSeries.C (algebraMap R₀ L₀ (rename Sum.inr f))
      let εC : HahnSeries ℤ L₀ := HahnSeries.C (algebraMap K L₀ ε)
      let QC : HahnSeries ℤ L₀ := HahnSeries.C (algebraMap R₀ L₀ (rename Sum.inl Q))
      let cC : HahnSeries ℤ L₀ := HahnSeries.C (algebraMap K L₀ c)
      let sd : HahnSeries ℤ L₀ := HahnSeries.single (d : ℤ) 1
      let Bh : HahnSeries ℤ L₀ := Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : L₀)) b
      let numA : HahnSeries ℤ L₀ := -(fC + εC * HahnSeries.single (1 : ℤ) 1)
      let numB : HahnSeries ℤ L₀ := -fC
      let denA : HahnSeries ℤ L₀ := QC * sd * Bh
      let denB : HahnSeries ℤ L₀ := QC * sd * cC
      have hφA_Y : φA (X (Sum.inr (Sum.inl ()))) = numA * denA⁻¹ := fiberHahnHom_X_Y Q d b f ε
      have hφB_Y : φB (X (Sum.inr (Sum.inl ()))) = numB * denB⁻¹ := by
        dsimp only [φB, numB, denB, fC, QC, sd, cC]
        rw [fiberHahnHom_X_Y, map_zero, map_zero, zero_mul, add_zero, Polynomial.aeval_C,
          HahnSeries.algebraMap_apply]
      have hQC_ord : QC.orderTop = (0 : WithTop ℤ) := by
        dsimp only [QC]; rw [HahnSeries.C_apply, HahnSeries.orderTop_single hQ_ne]; rfl
      have hcC_ord : cC.orderTop = (0 : WithTop ℤ) := by
        dsimp only [cC]; rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc_ne]; rfl
      have hsd_ord : sd.orderTop = ((d : ℤ) : WithTop ℤ) :=
        HahnSeries.orderTop_single one_ne_zero
      have hdenA_ord : denA.orderTop = ((d : ℤ) : WithTop ℤ) := by
        dsimp only [denA]
        rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hQC_ord, hsd_ord, hBunit.1]
        change (0 : WithTop ℤ) + ((d : ℤ) : WithTop ℤ) + (0 : WithTop ℤ) = ((d : ℤ) : WithTop ℤ)
        rw [zero_add, add_zero]
      have hdenB_ord : denB.orderTop = ((d : ℤ) : WithTop ℤ) := by
        dsimp only [denB]
        rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hQC_ord, hsd_ord, hcC_ord]
        change (0 : WithTop ℤ) + ((d : ℤ) : WithTop ℤ) + (0 : WithTop ℤ) = ((d : ℤ) : WithTop ℤ)
        rw [zero_add, add_zero]
      have hfC_ge : (0 : WithTop ℤ) ≤ fC.orderTop := by
        dsimp only [fC]; rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le
      have hnumB_ge : (0 : WithTop ℤ) ≤ numB.orderTop := by
        dsimp only [numB]; rw [HahnSeries.orderTop_neg]; exact hfC_ge
      have hnumA_ge : (0 : WithTop ℤ) ≤ numA.orderTop := by
        dsimp only [numA]
        rw [HahnSeries.orderTop_neg]
        refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
        refine le_min hfC_ge ?_
        have h1 : (0 : WithTop ℤ) ≤ εC.orderTop := by
          dsimp only [εC]; rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le
        have h2 : (0 : WithTop ℤ) ≤ (HahnSeries.single (1 : ℤ) (1 : L₀)).orderTop :=
          le_trans (WithTop.coe_le_coe.mpr (by omega)) HahnSeries.orderTop_single_le
        simpa using (add_le_add h1 h2).trans HahnSeries.orderTop_add_le_mul
      have hA_ord : ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ (φA (X (Sum.inr (Sum.inl ())))).orderTop := by
        rw [hφA_Y]
        simpa using hahn_orderTop_div_ge hnumA_ge hdenA_ord
      have hB_ord : ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ (φB (X (Sum.inr (Sum.inl ())))).orderTop := by
        rw [hφB_Y]
        simpa using hahn_orderTop_div_ge hnumB_ge hdenB_ord
      refine ⟨hA_ord, hB_ord, ?_⟩
      have hdenA_ne : denA ≠ 0 :=
        HahnSeries.orderTop_ne_top.mp (by rw [hdenA_ord]; exact WithTop.coe_ne_top)
      have hdenB_ne : denB ≠ 0 :=
        HahnSeries.orderTop_ne_top.mp (by rw [hdenB_ord]; exact WithTop.coe_ne_top)
      have hdiff_eq : φA (X (Sum.inr (Sum.inl ()))) - φB (X (Sum.inr (Sum.inl ()))) =
          ((numA - numB) * denB + numB * (denB - denA)) * (denA * denB)⁻¹ := by
        rw [hφA_Y, hφB_Y]
        field_simp [hdenA_ne, hdenB_ne]
        ring
      have hterm1 : (((d : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ ((numA - numB) * denB).orderTop := by
        have hns : ((1 : ℤ) : WithTop ℤ) ≤ (numA - numB).orderTop := by
          have heq : numA - numB = -(εC * HahnSeries.single (1 : ℤ) 1) := by
            dsimp only [numA, numB]; ring
          rw [heq, HahnSeries.orderTop_neg]
          have h1 : (0 : WithTop ℤ) ≤ εC.orderTop := by
            dsimp only [εC]; rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le
          have h2 : ((1 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (1 : ℤ) (1 : L₀)).orderTop :=
            HahnSeries.orderTop_single_le
          simpa using (add_le_add h1 h2).trans HahnSeries.orderTop_add_le_mul
        have hsum := (add_le_add hns (le_of_eq hdenB_ord.symm)).trans HahnSeries.orderTop_add_le_mul
        rw [← WithTop.coe_add, add_comm] at hsum
        exact hsum
      have hterm2 : (((d : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (numB * (denB - denA)).orderTop := by
        have hds : (((d : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (denB - denA).orderTop := by
          have heq : denB - denA = -(QC * sd * (Bh - cC)) := by dsimp only [denA, denB]; ring
          rw [heq, HahnSeries.orderTop_neg]
          have hqsd : ((d : ℤ) : WithTop ℤ) ≤ (QC * sd).orderTop := by
            rw [HahnSeries.orderTop_mul, hQC_ord, hsd_ord]
            change ((d : ℤ) : WithTop ℤ) ≤ (0 : WithTop ℤ) + ((d : ℤ) : WithTop ℤ)
            rw [zero_add]
          have hmul := (add_le_add hqsd hBunit.2).trans HahnSeries.orderTop_add_le_mul
          rwa [← WithTop.coe_add] at hmul
        have hmul := (add_le_add hnumB_ge hds).trans HahnSeries.orderTop_add_le_mul
        simpa using hmul
      have hnum_ge : (((d : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
          ((numA - numB) * denB + numB * (denB - denA)).orderTop :=
        le_trans (le_min hterm1 hterm2) HahnSeries.min_orderTop_le_orderTop_add
      have hden_ord : (denA * denB).orderTop = (((d : ℤ) + (d : ℤ) : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, hdenA_ord, hdenB_ord, ← WithTop.coe_add]
      rw [hdiff_eq]
      have hdiv := hahn_orderTop_div_ge hnum_ge hden_ord
      have hidx : ((d : ℤ) + 1) - ((d : ℤ) + (d : ℤ)) = -(d : ℤ) + 1 := by ring
      rwa [hidx] at hdiv
    · simp only [φA, φB, fiberVarWeight_Z, fiberHahnHom_X_Z, neg_zero, sub_self,
        HahnSeries.orderTop_zero, le_top, and_true, and_self, HahnSeries.C_apply]
      exact HahnSeries.orderTop_single_le
  have hmul_step : ∀ (u v : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) (wu wv : ℤ),
      ((-wu : ℤ) : WithTop ℤ) ≤ (φA u).orderTop →
      ((-wu : ℤ) : WithTop ℤ) ≤ (φB u).orderTop →
      ((-wu + 1 : ℤ) : WithTop ℤ) ≤ (φA u - φB u).orderTop →
      ((-wv : ℤ) : WithTop ℤ) ≤ (φA v).orderTop →
      ((-wv : ℤ) : WithTop ℤ) ≤ (φB v).orderTop →
      ((-wv + 1 : ℤ) : WithTop ℤ) ≤ (φA v - φB v).orderTop →
      ((-(wu + wv) : ℤ) : WithTop ℤ) ≤ (φA (u * v)).orderTop ∧
      ((-(wu + wv) : ℤ) : WithTop ℤ) ≤ (φB (u * v)).orderTop ∧
      ((-(wu + wv) + 1 : ℤ) : WithTop ℤ) ≤ (φA (u * v) - φB (u * v)).orderTop := by
    intro u v wu wv huA huB huD hvA hvB hvD
    rw [map_mul, map_mul]
    have hidx0 : -(wu + wv) = -wu + -wv := by ring
    have hidx1 : -(wu + wv) + 1 = (-wu + 1) + -wv := by ring
    have hidx2 : -(wu + wv) + 1 = -wu + (-wv + 1) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hidx0, WithTop.coe_add]
      exact (add_le_add huA hvA).trans HahnSeries.orderTop_add_le_mul
    · rw [hidx0, WithTop.coe_add]
      exact (add_le_add huB hvB).trans HahnSeries.orderTop_add_le_mul
    · have hde : φA u * φA v - φB u * φB v =
          (φA u - φB u) * φA v + φB u * (φA v - φB v) := by ring
      rw [hde]
      refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
      refine le_min ?_ ?_
      · rw [hidx1, WithTop.coe_add]
        exact (add_le_add huD hvA).trans HahnSeries.orderTop_add_le_mul
      · rw [hidx2, WithTop.coe_add]
        exact (add_le_add huB hvD).trans HahnSeries.orderTop_add_le_mul
  have hmono : ∀ (m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ) (a : K),
      ((-fiberMonoWeight d m : ℤ) : WithTop ℤ) ≤ (φA (monomial m a)).orderTop ∧
      ((-fiberMonoWeight d m : ℤ) : WithTop ℤ) ≤ (φB (monomial m a)).orderTop ∧
      ((-fiberMonoWeight d m + 1 : ℤ) : WithTop ℤ) ≤
        (φA (monomial m a) - φB (monomial m a)).orderTop := by
    intro m a
    induction m using Finsupp.induction with
    | zero =>
      rw [monomial_zero', fiberMonoWeight_zero, neg_zero, C_eq_algebraMap, AlgHom.commutes,
        AlgHom.commutes, sub_self, HahnSeries.orderTop_zero, HahnSeries.algebraMap_apply,
        HahnSeries.C_apply]
      exact ⟨HahnSeries.orderTop_single_le, HahnSeries.orderTop_single_le, le_top⟩
    | single_add v n m' hv hn ih =>
      have hsplit : monomial (Finsupp.single v n + m') a = X v ^ n * monomial m' a := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hpow : ∀ t : ℕ,
          ((-((t : ℤ) * fiberVarWeight d v) : ℤ) : WithTop ℤ) ≤ (φA (X v ^ t)).orderTop ∧
          ((-((t : ℤ) * fiberVarWeight d v) : ℤ) : WithTop ℤ) ≤ (φB (X v ^ t)).orderTop ∧
          ((-((t : ℤ) * fiberVarWeight d v) + 1 : ℤ) : WithTop ℤ) ≤
            (φA (X v ^ t) - φB (X v ^ t)).orderTop := by
        intro t
        induction t with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, neg_zero, pow_zero, map_one, sub_self,
            HahnSeries.orderTop_one, HahnSeries.orderTop_zero, le_top, and_true]
          exact ⟨le_rfl, le_rfl⟩
        | succ t iht =>
          rw [pow_succ]
          have hst := hmul_step (X v ^ t) (X v) ((t : ℤ) * fiberVarWeight d v) (fiberVarWeight d v)
            iht.1 iht.2.1 iht.2.2 (hvar v).1 (hvar v).2.1 (hvar v).2.2
          have heq : (t : ℤ) * fiberVarWeight d v + fiberVarWeight d v =
              ((t + 1 : ℕ) : ℤ) * fiberVarWeight d v := by push_cast; ring
          rwa [heq] at hst
      have hsn : fiberMonoWeight d (Finsupp.single v n) = (n : ℤ) * fiberVarWeight d v := by
        rw [← fiberMonoWeight_eq_sum]
        by_cases hn0 : n = 0
        · simp [hn0]
        · rw [Finsupp.support_single v hn0, Finset.sum_singleton, Finsupp.single_eq_same]
      rw [hsplit, fiberMonoWeight_add, hsn]
      exact hmul_step (X v ^ n) (monomial m' a) ((n : ℤ) * fiberVarWeight d v)
        (fiberMonoWeight d m') (hpow n).1 (hpow n).2.1 (hpow n).2.2 ih.1 ih.2.1 ih.2.2
  constructor
  · rw [H.as_sum, map_sum]
    refine hahn_orderTop_sum_ge H.support _ (-k) fun m hm ↦ ?_
    exact (WithTop.coe_le_coe.mpr (by have := hH m hm; omega)).trans (hmono m (H.coeff m)).1
  · rw [H.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine hahn_orderTop_sum_ge H.support _ (-k + 1) fun m hm ↦ ?_
    exact (WithTop.coe_le_coe.mpr (by have := hH m hm; omega)).trans (hmono m (H.coeff m)).2.2

/-- For any polynomial `H` with all monomials of weight `≤ k`, the coefficient at `-k` of
`φ_A H` agrees with that of `φ_B (fiberCompS d k H)`. -/
theorem fiberHahnHom_coeff_eq_graded {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {b : Polynomial K} (hb0 : b.eval 0 ≠ 0) (f : MvPolynomial (Fin 2) K) (ε : K)
    {k : ℤ} {H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K}
    (hH : ∀ m ∈ H.support, fiberMonoWeight d m ≤ k) :
    (fiberHahnHom Q d b f ε H).coeff (-k) =
      (fiberHahnHom Q d (Polynomial.C (b.eval 0)) f 0 (fiberCompS d k H)).coeff (-k) := by
  have hsub := (fiberHahnHom_orderTop_and_sub hQ d hb0 f ε hH).2
  have hdiff0 : (fiberHahnHom Q d b f ε H -
      fiberHahnHom Q d (Polynomial.C (b.eval 0)) f 0 H).coeff (-k) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hsub)
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hdiff0
  rw [hdiff0]
  have hBcomp := fiberQuotHahnHom_gradedComp hQ d hb0 f k (Ideal.Quotient.mk _ H)
  rw [gradedComp_mk, fiberQuotHahnHom_mk, fiberQuotHahnHom_mk] at hBcomp
  have hc := congr_arg (fun s : HahnSeries ℤ (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) ↦
    s.coeff (-k)) hBcomp
  rw [HahnSeries.coeff_single_same] at hc
  exact hc.symm

end HahnEmbedding

/-! ### 4. Hahn-series filtration, leading symbol, and LFI homogenization -/

section Filtration

variable {K : Type*} [Field K] {σ : Type*}

/-- The `ℤ`-indexed filtration on `FiberQuot Q d b f ε` induced by the `HahnSeries` valuation:
`a ∈ fiberFilt ... k` iff `(-k : WithTop ℤ) ≤ (fiberQuotHahnHom ... a).orderTop`. -/
noncomputable def fiberFilt (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) (hQ : Q ≠ 0) (hb0 : b.eval 0 ≠ 0) (k : ℤ) :
    Submodule K (FiberQuot Q d b f ε) where
  carrier := { a | ((-k : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 a).orderTop }
  add_mem' {a₁ a₂} h₁ h₂ := by
    change ((-k : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 (a₁ + a₂)).orderTop
    rw [map_add]
    exact (le_min h₁ h₂).trans HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by
    change ((-k : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 0).orderTop
    rw [map_zero, HahnSeries.orderTop_zero]
    exact le_top
  smul_mem' c {a} ha := by
    change ((-k : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 (c • a)).orderTop
    rw [map_smul, Algebra.smul_def, HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    have h0 : (0 : WithTop ℤ) ≤ (HahnSeries.single (0 : ℤ)
        (algebraMap K (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) c)).orderTop :=
      HahnSeries.orderTop_single_le
    simpa using (add_le_add h0 ha).trans HahnSeries.orderTop_add_le_mul

private lemma support_weight_le_add {d : ℕ} {k : ℤ}
    {p q : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K}
    (hp : ∀ m ∈ p.support, fiberMonoWeight d m ≤ k)
    (hq : ∀ m ∈ q.support, fiberMonoWeight d m ≤ k) :
    ∀ m ∈ (p + q).support, fiberMonoWeight d m ≤ k := fun m hm ↦ by
  classical
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private lemma support_weight_le_mul {d : ℕ} {k l : ℤ}
    {p q : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K}
    (hp : ∀ m ∈ p.support, fiberMonoWeight d m ≤ k)
    (hq : ∀ m ∈ q.support, fiberMonoWeight d m ≤ l) :
    ∀ m ∈ (p * q).support, fiberMonoWeight d m ≤ k + l := fun m hm ↦ by
  classical
  rw [mem_support_iff, coeff_mul] at hm
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hadd : uv.1 + uv.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [← hadd, fiberMonoWeight_add]
  exact add_le_add (hp uv.1 (mem_support_iff.mpr (left_ne_zero_of_mul hne)))
    (hq uv.2 (mem_support_iff.mpr (right_ne_zero_of_mul hne)))

private lemma support_weight_fiberPoly_sub (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) :
    ∀ m ∈ (fiberPoly Q d b f ε - fiberPoly Q d (Polynomial.C (b.eval 0)) f 0).support,
      fiberMonoWeight d m ≤ -1 := by
  classical
  have hdvd : Polynomial.X ∣ b - Polynomial.C (b.eval 0) :=
    Polynomial.X_dvd_iff.mpr (by simp [Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨b₁, hb₁⟩ := hdvd
  have hdiff : fiberPoly Q d b f ε - fiberPoly Q d (Polynomial.C (b.eval 0)) f 0 =
      (rename (Sum.inl ∘ Option.some) Q * (X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())))) *
        (X (Sum.inl none) * Polynomial.aeval (X (Sum.inl none)) b₁) +
      C ε * X (Sum.inl none) := by
    have haev : Polynomial.aeval (X (Sum.inl none) : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) b -
        C (b.eval 0) =
        X (Sum.inl none) * Polynomial.aeval (X (Sum.inl none)) b₁ := by
      have h := congr_arg
        (Polynomial.aeval (X (Sum.inl none) : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K)) hb₁
      rw [map_sub, Polynomial.aeval_C, map_mul, Polynomial.aeval_X, ← C_eq_algebraMap] at h
      exact h
    simp only [fiberPoly_def, fiberCoeff_def, linearHypersurface_def, Polynomial.aeval_C,
      map_zero, zero_mul, add_zero, map_mul, map_pow, rename_X, rename_C, rename_rename,
      ← C_eq_algebraMap]
    have hren : rename (Sum.inl : Option σ → Option σ ⊕ Unit ⊕ Fin 2)
        (Polynomial.aeval (X none : MvPolynomial (Option σ) K) b) =
        Polynomial.aeval (X (Sum.inl none)) b := by
      rw [← Polynomial.aeval_algHom_apply, rename_X]
    rw [hren]
    linear_combination
      rename (Sum.inl ∘ Option.some) Q * X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())) * haev
  rw [hdiff]
  clear hdiff hb₁
  have hQ0 : ∀ m ∈ (rename (Sum.inl ∘ Option.some) Q :
      MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support, fiberMonoWeight d m ≤ 0 := by
    have hQhom : fiberCompS d 0 (rename (Sum.inl ∘ Option.some) Q) =
        rename (Sum.inl ∘ Option.some) Q := by
      induction Q using MvPolynomial.induction_on with
      | C a => rw [rename_C]; exact fiberCompS_C d a
      | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
      | mul_X p i ih =>
        rw [map_mul, rename_X]
        simpa using fiberCompS_mul_hom d 0 0 ih (fiberCompS_X d (Sum.inl (some i)))
    intro m hm
    exact le_of_eq ((fiberCompS_eq_self_iff d 0 _).mp hQhom m hm)
  have hxdY0 : ∀ m ∈ (X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())) :
      MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support, fiberMonoWeight d m ≤ 0 := by
    have hhom : fiberCompS (K := K) (σ := σ) d 0
        (X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))) =
        X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ())) := by
      have hx := fiberCompS_pow_hom d (-1) (fiberCompS_X (K := K) (σ := σ) d (Sum.inl none)) d
      have hy := fiberCompS_X (K := K) (σ := σ) d (Sum.inr (Sum.inl ()))
      have hmul := fiberCompS_mul_hom d ((d : ℤ) * (-1)) (d : ℤ) hx hy
      have heq : (d : ℤ) * (-1) + (d : ℤ) = 0 := by ring
      rwa [heq] at hmul
    intro m hm
    exact le_of_eq ((fiberCompS_eq_self_iff d 0 _).mp hhom m hm)
  have hx1 : ∀ m ∈ (X (Sum.inl none) : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support,
      fiberMonoWeight d m ≤ -1 := fun m hm ↦
    le_of_eq ((fiberCompS_eq_self_iff d (-1) _).mp (fiberCompS_X d (Sum.inl none)) m hm)
  have hb₁_le : ∀ m ∈ (Polynomial.aeval (X (Sum.inl none) :
      MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) b₁).support, fiberMonoWeight d m ≤ 0 := by
    induction b₁ using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add]; exact support_weight_le_add ihp ihq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, ← C_eq_algebraMap]
      have hC : ∀ m ∈ (C a : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support,
          fiberMonoWeight d m ≤ 0 := fun m hm ↦
        le_of_eq ((fiberCompS_eq_self_iff d 0 _).mp (fiberCompS_C d a) m hm)
      have hxn : ∀ m ∈ (X (Sum.inl none) ^ n : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support,
          fiberMonoWeight d m ≤ 0 := by
        have hhom := fiberCompS_pow_hom d (-1) (fiberCompS_X (K := K) (σ := σ) d (Sum.inl none)) n
        intro m hm
        rw [(fiberCompS_eq_self_iff d ((n : ℤ) * (-1)) _).mp hhom m hm]
        omega
      simpa using support_weight_le_mul hC hxn
  have hCε : ∀ m ∈ (C ε : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support,
      fiberMonoWeight d m ≤ 0 := fun m hm ↦
    le_of_eq ((fiberCompS_eq_self_iff d 0 _).mp (fiberCompS_C d ε) m hm)
  refine support_weight_le_add ?_ fun m hm ↦ by
    have hle := support_weight_le_mul hCε hx1 m hm
    omega
  have hL : ∀ m ∈ (rename (Sum.inl ∘ Option.some) Q *
      (X (Sum.inl none) ^ d * X (Sum.inr (Sum.inl ()))) :
      MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support, fiberMonoWeight d m ≤ 0 := by
    simpa using support_weight_le_mul hQ0 hxdY0
  have hR : ∀ m ∈ (X (Sum.inl none) * Polynomial.aeval (X (Sum.inl none)) b₁ :
      MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support, fiberMonoWeight d m ≤ -1 := by
    simpa using support_weight_le_mul hx1 hb₁_le
  simpa using support_weight_le_mul hL hR

/-- Lifting lemma: every element `a ∈ fiberFilt Q d b f ε hQ hb0 k` has a polynomial representative
`H` whose support consists solely of monomials of weight `≤ k`. -/
theorem exists_lift_weight_le {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) {k : ℤ}
    {a : FiberQuot Q d b f ε} (ha : a ∈ fiberFilt Q d b f ε hQ hb0 k) :
    ∃ H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K,
      Ideal.Quotient.mk _ H = a ∧ ∀ m ∈ H.support, fiberMonoWeight d m ≤ k := by
  classical
  have hstep : ∀ (N : ℕ) (W : ℤ) (H : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K),
      Ideal.Quotient.mk _ H = a → (W - k).toNat ≤ N →
      (∀ m ∈ H.support, fiberMonoWeight d m ≤ W) →
      ∃ H' : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K,
        Ideal.Quotient.mk _ H' = a ∧ ∀ m ∈ H'.support, fiberMonoWeight d m ≤ k := by
    intro N
    induction N with
    | zero =>
      intro W H hH hN hW
      have hWk : W ≤ k := by omega
      exact ⟨H, hH, fun m hm ↦ (hW m hm).trans hWk⟩
    | succ N ih =>
      intro W H hH hN hW
      by_cases hWk : W ≤ k
      · exact ⟨H, hH, fun m hm ↦ (hW m hm).trans hWk⟩
      · have hkltW : k < W := lt_of_not_ge hWk
        have hcoeff0 : (fiberHahnHom Q d b f ε H).coeff (-W) = 0 := by
          have haH : ((-k : ℤ) : WithTop ℤ) ≤ (fiberHahnHom Q d b f ε H).orderTop := by
            rw [← fiberQuotHahnHom_mk Q d b f ε hQ hb0 H, hH]; exact ha
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le haH)
        have hBcoeff0 :
            (fiberHahnHom Q d (Polynomial.C (b.eval 0)) f 0 (fiberCompS d W H)).coeff (-W) = 0 := by
          rw [← fiberHahnHom_coeff_eq_graded hQ d hb0 f ε hW, hcoeff0]
        have hB0 : fiberHahnHom Q d (Polynomial.C (b.eval 0)) f 0 (fiberCompS d W H) = 0 := by
          rw [fiberHahnHom_graded_hom hQ d hb0 f W (fiberCompS_idem d W H), hBcoeff0, map_zero]
        have hmem_span : fiberCompS d W H ∈
            Ideal.span {fiberPoly Q d (Polynomial.C (b.eval 0)) f 0} := by
          rw [← ker_fiberHahnHom hQ d (by simpa using hb0) hf 0]
          exact hB0
        rcases Ideal.mem_span_singleton.mp hmem_span with ⟨q, hq⟩
        have hqW : fiberCompS d W H =
            fiberPoly Q d (Polynomial.C (b.eval 0)) f 0 * fiberCompS d W q := by
          have h := congr_arg (fiberCompS d W) hq
          rw [fiberCompS_idem, fiberCompS_mul_hom_zero d W
            (fiberCompS_gradedPoly Q d (b.eval 0) f)] at h
          exact h
        let H' := H - fiberPoly Q d b f ε * fiberCompS d W q
        have hH'_mk : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d b f ε}) H' = a := by
          dsimp only [H']
          rw [map_sub, map_mul,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
            zero_mul, sub_zero, hH]
        have hH'_eq : H' = (H - fiberCompS d W H) +
            (C (-1 : K) * (fiberPoly Q d b f ε - fiberPoly Q d (Polynomial.C (b.eval 0)) f 0)) *
              fiberCompS d W q := by
          dsimp only [H']; rw [hqW, map_neg, map_one]; ring
        have hpart1 : ∀ m ∈ (H - fiberCompS d W H).support, fiberMonoWeight d m ≤ W - 1 := by
          intro m hm
          have hcoeff_ne : (H - fiberCompS d W H).coeff m ≠ 0 := mem_support_iff.mp hm
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_fiberCompS] at hcoeff_ne
          split_ifs at hcoeff_ne with hwm
          · exact absurd (sub_self _) hcoeff_ne
          · rw [sub_zero] at hcoeff_ne
            have hle := hW m (mem_support_iff.mpr hcoeff_ne)
            omega
        have hpart2 : ∀ m ∈ ((C (-1 : K) * (fiberPoly Q d b f ε -
            fiberPoly Q d (Polynomial.C (b.eval 0)) f 0)) * fiberCompS d W q).support,
            fiberMonoWeight d m ≤ W - 1 := by
          have hCneg : ∀ m ∈ (C (-1 : K) : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support,
              fiberMonoWeight d m ≤ 0 := fun m hm ↦
            le_of_eq ((fiberCompS_eq_self_iff d 0 _).mp (fiberCompS_C d (-1)) m hm)
          have hneg : ∀ m ∈ (C (-1 : K) * (fiberPoly Q d b f ε -
              fiberPoly Q d (Polynomial.C (b.eval 0)) f 0)).support,
              fiberMonoWeight d m ≤ -1 := fun m hm ↦ by
            have hle := support_weight_le_mul hCneg (support_weight_fiberPoly_sub Q d b f ε) m hm
            omega
          have hqW_le : ∀ m ∈ (fiberCompS d W q).support, fiberMonoWeight d m ≤ W := fun m hm ↦
            le_of_eq ((fiberCompS_eq_self_iff d W _).mp (fiberCompS_idem d W q) m hm)
          intro m hm
          have hle := support_weight_le_mul hneg hqW_le m hm
          omega
        refine ih (W - 1) H' hH'_mk (by omega) ?_
        rw [hH'_eq]
        exact support_weight_le_add hpart1 hpart2
  obtain ⟨H, hH⟩ := Ideal.Quotient.mk_surjective a
  rcases H.support.eq_empty_or_nonempty with hemp | hne
  · exact ⟨H, hH, fun m hm ↦ by simp [hemp] at hm⟩
  · obtain ⟨m₀, _, hmax⟩ := H.support.exists_max_image (fiberMonoWeight d) hne
    let W : ℤ := max k (fiberMonoWeight d m₀)
    refine hstep (W - k).toNat W H hH le_rfl fun m hm ↦
      (hmax m hm).trans (le_max_right _ _)

/-- Every element in `fiberFilt ... (-1)` is divisible by `mk (X (inl none))`. -/
theorem dvd_of_mem_fiberFilt_neg_one {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {b : Polynomial K} (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (ε : K) {a : FiberQuot Q d b f ε} (ha : a ∈ fiberFilt Q d b f ε hQ hb0 (-1)) :
    Ideal.Quotient.mk _ (X (Sum.inl none)) ∣ a := by
  classical
  obtain ⟨H, rfl, hH⟩ := exists_lift_weight_le hQ d hb0 hf ε ha
  let q : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K :=
    ∑ m ∈ H.support, monomial (m - Finsupp.single (Sum.inl none) 1) (H.coeff m)
  refine ⟨Ideal.Quotient.mk _ q, ?_⟩
  rw [← map_mul]
  congr 1
  conv_lhs => rw [H.as_sum]
  dsimp only [q]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hwm := hH m hm
  rw [fiberMonoWeight_def] at hwm
  have hnn : (0 : ℤ) ≤ (m (Sum.inr (Sum.inl ())) : ℤ) * d :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmx : 1 ≤ m (Sum.inl none) := by omega
  have hadd : Finsupp.single (Sum.inl none) 1 + (m - Finsupp.single (Sum.inl none) 1) = m := by
    ext v
    by_cases hv : v = Sum.inl none
    · subst hv; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hv]
  rw [X, monomial_mul_monomial, one_mul, hadd]

/-- Leading-symbol map `fiberGr k : fiberFilt ... k →ₗ[K] GradedFiberQuot Q d (b.eval 0) f`. -/
noncomputable def fiberGr (Q : MvPolynomial σ K) (d : ℕ) (b : Polynomial K)
    (f : MvPolynomial (Fin 2) K) (ε : K) (hQ : Q ≠ 0) (hb0 : b.eval 0 ≠ 0)
    (hf : Irreducible f) (k : ℤ) :
    fiberFilt Q d b f ε hQ hb0 k →ₗ[K] GradedFiberQuot Q d (b.eval 0) f where
  toFun a := Ideal.Quotient.mk _
    (fiberCompS d k (Classical.choose (exists_lift_weight_le hQ d hb0 hf ε a.2)))
  map_add' a₁ a₂ := by
    apply fiberQuotHahnHom_injective hQ d (by simpa using hb0) hf 0
    have hspec : ∀ a : fiberFilt Q d b f ε hQ hb0 k,
        fiberQuotHahnHom Q d (Polynomial.C (b.eval 0)) f 0 hQ (by simpa using hb0)
          (Ideal.Quotient.mk _
            (fiberCompS d k (Classical.choose (exists_lift_weight_le hQ d hb0 hf ε a.2)))) =
        HahnSeries.single (-k) ((fiberQuotHahnHom Q d b f ε hQ hb0 a.1).coeff (-k)) := fun a ↦ by
      have hs := Classical.choose_spec (exists_lift_weight_le hQ d hb0 hf ε a.2)
      rw [fiberQuotHahnHom_mk, fiberHahnHom_graded_hom hQ d hb0 f k (fiberCompS_idem d k _),
        ← fiberHahnHom_coeff_eq_graded hQ d hb0 f ε hs.2,
        ← fiberQuotHahnHom_mk Q d b f ε hQ hb0, hs.1]
    rw [map_add, hspec (a₁ + a₂), hspec a₁, hspec a₂, ← HahnSeries.single_add]
    congr 1
    change (fiberQuotHahnHom Q d b f ε hQ hb0 (a₁.1 + a₂.1)).coeff (-k) = _
    rw [map_add, HahnSeries.coeff_add]
  map_smul' r a := by
    apply fiberQuotHahnHom_injective hQ d (by simpa using hb0) hf 0
    have hspec : ∀ u : fiberFilt Q d b f ε hQ hb0 k,
        fiberQuotHahnHom Q d (Polynomial.C (b.eval 0)) f 0 hQ (by simpa using hb0)
          (Ideal.Quotient.mk _
            (fiberCompS d k (Classical.choose (exists_lift_weight_le hQ d hb0 hf ε u.2)))) =
        HahnSeries.single (-k) ((fiberQuotHahnHom Q d b f ε hQ hb0 u.1).coeff (-k)) := fun u ↦ by
      have hs := Classical.choose_spec (exists_lift_weight_le hQ d hb0 hf ε u.2)
      rw [fiberQuotHahnHom_mk, fiberHahnHom_graded_hom hQ d hb0 f k (fiberCompS_idem d k _),
        ← fiberHahnHom_coeff_eq_graded hQ d hb0 f ε hs.2,
        ← fiberQuotHahnHom_mk Q d b f ε hQ hb0, hs.1]
    rw [RingHom.id_apply, map_smul, hspec (r • a), hspec a, Algebra.smul_def,
      HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
    congr 1
    change (fiberQuotHahnHom Q d b f ε hQ hb0 (r • a.1)).coeff (-k) = _
    rw [map_smul, Algebra.smul_def, HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    have h0 : (0 : WithTop ℤ) ≤ (HahnSeries.single (0 : ℤ)
        (algebraMap K (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) r)).orderTop :=
      HahnSeries.orderTop_single_le
    have hc := hahn_coeff_mul_of_orderTop_ge h0 a.2
    rw [zero_add, HahnSeries.coeff_single_same] at hc
    exact hc

/-- Characterization of `fiberGr` via `fiberQuotHahnHom`. -/
theorem fiberQuotHahnHom_fiberGr {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) (k : ℤ)
    (a : fiberFilt Q d b f ε hQ hb0 k) :
    fiberQuotHahnHom Q d (Polynomial.C (b.eval 0)) f 0 hQ (by simpa using hb0)
        (fiberGr Q d b f ε hQ hb0 hf k a) =
      HahnSeries.single (-k) ((fiberQuotHahnHom Q d b f ε hQ hb0 a.1).coeff (-k)) := by
  have hs := Classical.choose_spec (exists_lift_weight_le hQ d hb0 hf ε a.2)
  change fiberQuotHahnHom Q d (Polynomial.C (b.eval 0)) f 0 hQ (by simpa using hb0)
      (Ideal.Quotient.mk _ (fiberCompS d k _)) = _
  rw [fiberQuotHahnHom_mk, fiberHahnHom_graded_hom hQ d hb0 f k (fiberCompS_idem d k _),
    ← fiberHahnHom_coeff_eq_graded hQ d hb0 f ε hs.2,
    ← fiberQuotHahnHom_mk Q d b f ε hQ hb0, hs.1]

/-- Every nonzero element of `FiberQuot Q d b f ε` has an exact filtration degree `k` where its
leading symbol `fiberGr k` is nonzero. -/
theorem exists_deg_fiberFilt_of_ne_zero {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {b : Polynomial K} (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (ε : K) {a : FiberQuot Q d b f ε} (ha : a ≠ 0) :
    ∃ (k : ℤ) (hmem : a ∈ fiberFilt Q d b f ε hQ hb0 k),
      fiberGr Q d b f ε hQ hb0 hf k ⟨a, hmem⟩ ≠ 0 := by
  have hφ_ne : fiberQuotHahnHom Q d b f ε hQ hb0 a ≠ 0 := fun h0 ↦
    ha (fiberQuotHahnHom_injective hQ d hb0 hf ε (h0.trans (map_zero _).symm))
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hφ_ne)
  have hmem : a ∈ fiberFilt Q d b f ε hQ hb0 (-n) := by
    change ((-(-n) : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 a).orderTop
    rw [neg_neg, hn]
  refine ⟨-n, hmem, fun h0 ↦ ?_⟩
  have hφ0 := congr_arg (fiberQuotHahnHom Q d (Polynomial.C (b.eval 0)) f 0 hQ (by simpa using hb0))
    h0
  rw [fiberQuotHahnHom_fiberGr, map_zero, neg_neg] at hφ0
  have hc0 := congr_arg (fun s : HahnSeries ℤ (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) ↦
    s.coeff n) hφ0
  rw [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc0
  exact HahnSeries.coeff_orderTop_ne hn.symm hc0

/-- Monotonicity of `fiberFilt` in the filtration index. -/
theorem fiberFilt_mono {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) (f : MvPolynomial (Fin 2) K) (ε : K) {k₁ k₂ : ℤ} (hle : k₁ ≤ k₂) :
    fiberFilt Q d b f ε hQ hb0 k₁ ≤ fiberFilt Q d b f ε hQ hb0 k₂ := fun _ ha ↦ by
  have h : ((-k₂ : ℤ) : WithTop ℤ) ≤ ((-k₁ : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
  exact h.trans ha

/-- The unit `1` lies in filtration degree `0`. -/
theorem fiberFilt_one {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) (f : MvPolynomial (Fin 2) K) (ε : K) :
    (1 : FiberQuot Q d b f ε) ∈ fiberFilt Q d b f ε hQ hb0 0 := by
  change ((-0 : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 1).orderTop
  rw [neg_zero, map_one, HahnSeries.orderTop_one]; exact le_rfl

/-- Multiplicativity of `fiberFilt`. -/
theorem fiberFilt_mul {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) (f : MvPolynomial (Fin 2) K) (ε : K) {k₁ k₂ : ℤ}
    {a₁ a₂ : FiberQuot Q d b f ε} (h₁ : a₁ ∈ fiberFilt Q d b f ε hQ hb0 k₁)
    (h₂ : a₂ ∈ fiberFilt Q d b f ε hQ hb0 k₂) :
    a₁ * a₂ ∈ fiberFilt Q d b f ε hQ hb0 (k₁ + k₂) := by
  change ((-(k₁ + k₂) : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 (a₁ * a₂)).orderTop
  rw [map_mul, neg_add, WithTop.coe_add]
  exact (add_le_add h₁ h₂).trans HahnSeries.orderTop_add_le_mul

/-- The leading symbol `fiberGr k a` is homogeneous of degree `k`. -/
theorem gradedComp_fiberGr {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) (k : ℤ)
    (a : fiberFilt Q d b f ε hQ hb0 k) :
    gradedComp Q d (b.eval 0) f k (fiberGr Q d b f ε hQ hb0 hf k a) =
      fiberGr Q d b f ε hQ hb0 hf k a := by
  change gradedComp Q d (b.eval 0) f k (Ideal.Quotient.mk _ (fiberCompS d k _)) = _
  rw [gradedComp_mk, fiberCompS_idem]
  rfl

/-- Kernel characterization of the leading symbol `fiberGr k`. -/
theorem fiberGr_eq_zero_iff {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) (k : ℤ)
    (a : fiberFilt Q d b f ε hQ hb0 k) :
    fiberGr Q d b f ε hQ hb0 hf k a = 0 ↔ a.1 ∈ fiberFilt Q d b f ε hQ hb0 (k - 1) := by
  constructor
  · intro h0
    have hφ0 := congr_arg
      (fiberQuotHahnHom Q d (Polynomial.C (b.eval 0)) f 0 hQ (by simpa using hb0)) h0
    rw [fiberQuotHahnHom_fiberGr, map_zero] at hφ0
    have hc0 := congr_arg (fun s : HahnSeries ℤ (FractionRing (MvPolynomial (σ ⊕ Fin 2) K)) ↦
      s.coeff (-k)) hφ0
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc0
    have hgt := hahn_orderTop_sub_single_gt a.2
    rw [hc0, map_zero, sub_zero] at hgt
    change ((-(k - 1) : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 a.1).orderTop
    have hidx : -(k - 1) = -k + 1 := by ring
    rwa [hidx]
  · intro hprev
    apply fiberQuotHahnHom_injective hQ d (by simpa using hb0) hf 0
    rw [fiberQuotHahnHom_fiberGr, map_zero]
    have hlt : ((-k : ℤ) : WithTop ℤ) < (fiberQuotHahnHom Q d b f ε hQ hb0 a.1).orderTop :=
      (WithTop.coe_lt_coe.mpr (by omega)).trans_le hprev
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt, map_zero]

/-- Multiplicativity of the leading symbol `fiberGr`. -/
theorem fiberGr_mul {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) (k₁ k₂ : ℤ)
    (a₁ : fiberFilt Q d b f ε hQ hb0 k₁) (a₂ : fiberFilt Q d b f ε hQ hb0 k₂) :
    fiberGr Q d b f ε hQ hb0 hf (k₁ + k₂)
        ⟨a₁.1 * a₂.1, fiberFilt_mul hQ d hb0 f ε a₁.2 a₂.2⟩ =
      fiberGr Q d b f ε hQ hb0 hf k₁ a₁ * fiberGr Q d b f ε hQ hb0 hf k₂ a₂ := by
  apply fiberQuotHahnHom_injective hQ d (by simpa using hb0) hf 0
  rw [map_mul, fiberQuotHahnHom_fiberGr, fiberQuotHahnHom_fiberGr, fiberQuotHahnHom_fiberGr,
    HahnSeries.single_mul_single, map_mul, neg_add, hahn_coeff_mul_of_orderTop_ge a₁.2 a₂.2]

/-- The leading symbol of `1` in degree `0` is `1`. -/
theorem fiberGr_one {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K}
    (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) (ε : K) :
    fiberGr Q d b f ε hQ hb0 hf 0 ⟨1, fiberFilt_one hQ d hb0 f ε⟩ = 1 := by
  apply fiberQuotHahnHom_injective hQ d (by simpa using hb0) hf 0
  rw [fiberQuotHahnHom_fiberGr, map_one, map_one, neg_zero, HahnSeries.coeff_one]
  simp [← HahnSeries.C_apply]

/-- Homogenization of a nontrivial LFI higher derivation on `FiberQuot Q d b f ε` to a nontrivial
homogeneous LFI higher derivation on `GradedFiberQuot Q d (b.eval 0) f`. -/
theorem exists_homogenized_LFI_fiberQuot [Finite σ] {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {b : Polynomial K} (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (ε : K) {D : HigherDerivation K (FiberQuot Q d b f ε)} (hD : D.IsLFI)
    (hnt : D.kerSubalgebra hD.1 ≠ ⊤) :
    ∃ (M : ℚ) (Dh : HigherDerivation K (GradedFiberQuot Q d (b.eval 0) f)) (hDh : Dh.IsLFI),
      Dh.kerSubalgebra hDh.1 ≠ ⊤ ∧
      IsHomogeneousOfSlope (gradedComp Q d (b.eval 0) f) Dh M ∧
      (∀ (k : ℤ) (a : FiberQuot Q d b f ε) (ha : a ∈ fiberFilt Q d b f ε hQ hb0 k),
        a ∈ D.kerSubalgebra hD.1 →
        fiberGr Q d b f ε hQ hb0 hf k ⟨a, ha⟩ ∈ Dh.kerSubalgebra hDh.1) := by
  classical
  have hF_cover : ∀ a : FiberQuot Q d b f ε, ∃ k : ℤ, a ∈ fiberFilt Q d b f ε hQ hb0 k :=
    fun a ↦ by
      by_cases ha : a = 0
      · exact ⟨0, by rw [ha]; exact (fiberFilt Q d b f ε hQ hb0 0).zero_mem⟩
      · obtain ⟨k, hmem, _⟩ := exists_deg_fiberFilt_of_ne_zero hQ d hb0 hf ε ha
        exact ⟨k, hmem⟩
  have hF_sep : ∀ a : FiberQuot Q d b f ε, a ≠ 0 → ∃ k : ℤ, a ∉ fiberFilt Q d b f ε hQ hb0 k :=
    fun a ha ↦ by
      have hφ_ne : fiberQuotHahnHom Q d b f ε hQ hb0 a ≠ 0 := fun h0 ↦
        ha (fiberQuotHahnHom_injective hQ d hb0 hf ε (h0.trans (map_zero _).symm))
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hφ_ne)
      refine ⟨-n - 1, fun hmem ↦ ?_⟩
      change ((-(-n - 1) : ℤ) : WithTop ℤ) ≤
        (fiberQuotHahnHom Q d b f ε hQ hb0 a).orderTop at hmem
      rw [← hn, WithTop.coe_le_coe] at hmem
      omega
  have hgr_surj : ∀ k (u : GradedFiberQuot Q d (b.eval 0) f),
      gradedComp Q d (b.eval 0) f k u = u →
      ∃ a : fiberFilt Q d b f ε hQ hb0 k, fiberGr Q d b f ε hQ hb0 hf k a = u := fun k u hu ↦ by
    obtain ⟨H₀, rfl⟩ := Ideal.Quotient.mk_surjective u
    let H := fiberCompS d k H₀
    have hH_le : ∀ m ∈ H.support, fiberMonoWeight d m ≤ k := fun m hm ↦
      le_of_eq ((fiberCompS_eq_self_iff d k H).mp (fiberCompS_idem d k H₀) m hm)
    have hmem : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d b f ε}) H ∈
        fiberFilt Q d b f ε hQ hb0 k := by
      change ((-k : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 _).orderTop
      rw [fiberQuotHahnHom_mk]
      exact (fiberHahnHom_orderTop_and_sub hQ d hb0 f ε hH_le).1
    refine ⟨⟨Ideal.Quotient.mk _ H, hmem⟩, ?_⟩
    apply fiberQuotHahnHom_injective hQ d (by simpa using hb0) hf 0
    rw [fiberQuotHahnHom_fiberGr, fiberQuotHahnHom_mk,
      fiberHahnHom_coeff_eq_graded hQ d hb0 f ε hH_le, ← hu, gradedComp_mk, fiberQuotHahnHom_mk]
    dsimp only [H]
    rw [fiberCompS_idem d k H₀]
    exact (fiberHahnHom_graded_hom hQ d hb0 f k (fiberCompS_idem d k H₀)).symm
  let gen : Option σ ⊕ Unit ⊕ Fin 2 → FiberQuot Q d b f ε := fun v ↦ Ideal.Quotient.mk _ (X v)
  have hgen_mem : ∀ v, gen v ∈ fiberFilt Q d b f ε hQ hb0 (fiberVarWeight d v) := fun v ↦ by
    change ((-fiberVarWeight d v : ℤ) : WithTop ℤ) ≤ (fiberQuotHahnHom Q d b f ε hQ hb0 _).orderTop
    rw [fiberQuotHahnHom_mk]
    have hX : ∀ m ∈ (X v : MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K).support,
        fiberMonoWeight d m ≤ fiberVarWeight d v := fun m hm ↦
      le_of_eq ((fiberCompS_eq_self_iff d (fiberVarWeight d v) (X v)).mp (fiberCompS_X d v) m hm)
    exact (fiberHahnHom_orderTop_and_sub hQ d hb0 f ε hX).1
  have hF_span : ∀ k (a : FiberQuot Q d b f ε), a ∈ fiberFilt Q d b f ε hQ hb0 k →
      a ∈ Submodule.span K { x : FiberQuot Q d b f ε | ∃ m : (Option σ ⊕ Unit ⊕ Fin 2) →₀ ℕ,
        (∑ v ∈ m.support, (m v : ℤ) * fiberVarWeight d v) ≤ k ∧
        x = ∏ v ∈ m.support, gen v ^ m v } := fun k a ha ↦ by
    obtain ⟨H, rfl, hH⟩ := exists_lift_weight_le hQ d hb0 hf ε ha
    rw [H.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hmono : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d b f ε}) (monomial m (H.coeff m)) =
        H.coeff m • ∏ v ∈ m.support, gen v ^ m v := by
      change Ideal.Quotient.mkₐ K (Ideal.span {fiberPoly Q d b f ε}) (monomial m (H.coeff m)) = _
      rw [monomial_eq, C_mul', map_smul, Finsupp.prod, map_prod]
      simp only [map_pow, Ideal.Quotient.mkₐ_eq_mk, gen]
    rw [hmono]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, by
      rw [fiberMonoWeight_eq_sum]; exact hH m hm, rfl⟩)
  obtain ⟨M, Dh, hDh, hDh_nt, hDh_hom, _, hDh_gr⟩ :=
    exists_homogenized_LFI (fiberFilt Q d b f ε hQ hb0)
      (fun _ _ h ↦ fiberFilt_mono hQ d hb0 f ε h)
      (fiberFilt_one hQ d hb0 f ε) (fun _ _ _ _ h₁ h₂ ↦ fiberFilt_mul hQ d hb0 f ε h₁ h₂)
      hF_cover hF_sep
      (gradedComp Q d (b.eval 0) f) (gradedComp_idem Q d (b.eval 0) f)
      (gradedComp_orth Q d (b.eval 0) f)
      (gradedComp_sum Q d (b.eval 0) f) (gradedComp_mul Q d (b.eval 0) f)
      (gradedComp_one Q d (b.eval 0) f)
      (fiberGr Q d b f ε hQ hb0 hf)
      (gradedComp_fiberGr hQ d hb0 hf ε) (fiberGr_eq_zero_iff hQ d hb0 hf ε) hgr_surj
      (fiberGr_mul hQ d hb0 hf ε) (fiberGr_one hQ d hb0 hf ε)
      gen (fiberVarWeight d) hgen_mem hF_span hD hnt
  refine ⟨M, Dh, hDh, hDh_nt, hDh_hom, fun k a ha haker ↦ ?_⟩
  rw [mem_kerSubalgebra_iff] at haker ⊢
  intro n hn
  by_cases hex : ∃ l : ℤ, (n : ℚ) * M = l
  · rcases hex with ⟨l, hl⟩
    have hDn0 : D n a = 0 := haker n hn
    have hmem : D n a ∈ fiberFilt Q d b f ε hQ hb0 (k + l) := by
      rw [hDn0]; exact (fiberFilt Q d b f ε hQ hb0 _).zero_mem
    rw [hDh_gr k ⟨a, ha⟩ n l hl hmem]
    have h0 : (⟨D n a, hmem⟩ : fiberFilt Q d b f ε hQ hb0 (k + l)) = 0 := Subtype.ext hDn0
    rw [h0, map_zero]
  · push Not at hex
    exact (hDh_hom n k (fiberGr Q d b f ε hQ hb0 hf k ⟨a, ha⟩)
      (gradedComp_fiberGr hQ d hb0 hf ε k ⟨a, ha⟩)).2 hex

end Filtration

end MvPolynomial
