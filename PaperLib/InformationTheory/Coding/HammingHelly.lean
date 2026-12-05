module

public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Helly-Type Theorem for Hamming Balls (Alon–Jin–Sudakov)

This module proves the Alon–Jin–Sudakov (2024, Theorem 1.2) Helly-type theorem for intersections
of closed Hamming balls of radius `t` over an arbitrary alphabet `α`:

- **Skew Hamming-distance bound** (`TauCeti.card_le_two_pow_of_skew_hammingDist`): if families
  `x, y : Fin m → (ι → α)` satisfy `t < hammingDist (x i) (y i)` for all `i` and
  `hammingDist (x j) (y i) ≤ t` for all `j < i`, then `m ≤ 2 ^ (t + 1)`.
- **Helly-type reduction for Hamming balls**
  (`TauCeti.exists_subset_card_le_two_pow_hammingDist_le_iff` and
  `TauCeti.exists_subset_card_le_two_pow_biInter_hammingBall`): any finite family `S` of centers
  in `ι → α` admits a subfamily `T ⊆ S` of cardinality at most `2 ^ (t + 1)` with the exact same
  intersection of radius-`t` closed Hamming balls.
- **Tightness witnesses**: concrete sharpness witnesses at `t = 0` on `Fin 2 → Bool` (attaining
  `2 = 2 ^ 1`) and `t = 1` on `Fin 3 → Bool` (attaining `4 = 2 ^ 2`).

## Proof overview

Working over the characteristic-2 fraction field
`K = FractionRing (MvPolynomial ((Fin (t + 1) × ι) ⊕ ↥F) (ZMod 2))` (where `F` is the finite set
of symbols occurring in `x` and `y`), we consider the `2 ^ (t + 1)`-dimensional commutative
subset-convolution algebra `SubsetAlg K (t + 1)` on `Finset (Fin (t + 1)) → K`. In characteristic 2,
every singleton-supported element `u` satisfies `u * u = 0`, so the coordinate products
`U j = ∏ k, (1 + c(x j k) • u k)` and `W i = ∏ k, (1 + c(y i k) • u k)` multiply to
`∏_{k : x j k ≠ y i k} (1 + (c(x j k) + c(y i k)) • u k)`. Its top coefficient vanishes whenever
`hammingDist (x j) (y i) ≤ t` and is nonzero (witnessed by a coordinate specialization) whenever
`t < hammingDist (x i) (y i)`. Triangularity yields linear independence of `U` over `K`, whence
`m ≤ 2 ^ (t + 1)`.

## Main declarations

- `TauCeti.card_le_two_pow_of_skew_hammingDist`: skew Hamming-distance bound `≤ 2 ^ (t + 1)`.
- `TauCeti.exists_subset_card_le_two_pow_hammingDist_le_iff`: Alon–Jin–Sudakov Helly theorem for
  arbitrary alphabets.
- `TauCeti.exists_subset_card_le_two_pow_biInter_hammingBall`: set-intersection form using
  `TauCeti.hammingBall`.
- `TauCeti.hammingHelly_tight_zero_fin_two`, `TauCeti.hammingHelly_tight_one_fin_three`: concrete
  `[Nontrivial]` tightness witnesses at `t = 0` and `t = 1`.
-/

public section

open Finset Function

namespace TauCeti

/-! ### 1. Private characteristic-2 subset-convolution algebra -/

section SubsetAlg

/-- Commutative subset-convolution algebra `R[z₁, …, zₛ] / (z₁², …, zₛ²)` represented directly on
`Finset (Fin s) → R`. -/
private structure SubsetAlg (R : Type*) (s : ℕ) where
  coeff : Finset (Fin s) → R

namespace SubsetAlg

variable {R R' : Type*} {s : ℕ}

@[ext]
private lemma ext {f g : SubsetAlg R s} (h : ∀ S, f.coeff S = g.coeff S) : f = g := by
  cases f; cases g; congr; funext S; exact h S

private instance [Zero R] : Zero (SubsetAlg R s) := ⟨⟨fun _ ↦ 0⟩⟩

private instance [Add R] : Add (SubsetAlg R s) := ⟨fun f g ↦ ⟨fun S ↦ f.coeff S + g.coeff S⟩⟩

private instance [Neg R] : Neg (SubsetAlg R s) := ⟨fun f ↦ ⟨fun S ↦ -f.coeff S⟩⟩

private instance [Sub R] : Sub (SubsetAlg R s) := ⟨fun f g ↦ ⟨fun S ↦ f.coeff S - g.coeff S⟩⟩

private instance [SMul R' R] : SMul R' (SubsetAlg R s) := ⟨fun c f ↦ ⟨fun S ↦ c • f.coeff S⟩⟩

private instance [Zero R] [One R] : One (SubsetAlg R s) :=
  ⟨⟨fun S ↦ if S = ∅ then 1 else 0⟩⟩

private instance [CommSemiring R] : Mul (SubsetAlg R s) :=
  ⟨fun f g ↦ ⟨fun S ↦ ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)⟩⟩

@[simp] private lemma zero_coeff [Zero R] (S : Finset (Fin s)) : (0 : SubsetAlg R s).coeff S = 0 :=
  rfl

@[simp] private lemma add_coeff [Add R] (f g : SubsetAlg R s) (S : Finset (Fin s)) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl

@[simp] private lemma neg_coeff [Neg R] (f : SubsetAlg R s) (S : Finset (Fin s)) :
    (-f).coeff S = -f.coeff S := rfl

@[simp] private lemma sub_coeff [Sub R] (f g : SubsetAlg R s) (S : Finset (Fin s)) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl

@[simp] private lemma smul_coeff [SMul R' R] (c : R') (f : SubsetAlg R s) (S : Finset (Fin s)) :
    (c • f).coeff S = c • f.coeff S := rfl

@[simp] private lemma one_coeff [Zero R] [One R] (S : Finset (Fin s)) :
    (1 : SubsetAlg R s).coeff S = if S = ∅ then 1 else 0 := rfl

private lemma mul_coeff [CommSemiring R] (f g : SubsetAlg R s) (S : Finset (Fin s)) :
    (f * g).coeff S = ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T) := rfl

private instance [AddCommGroup R] : AddCommGroup (SubsetAlg R s) where
  add_assoc a b c := by ext S; exact add_assoc _ _ _
  zero_add a := by ext S; exact zero_add _
  add_zero a := by ext S; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by ext S; exact add_comm _ _
  neg_add_cancel a := by ext S; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext S; exact sub_eq_add_neg _ _

private lemma mul_comm_alg [CommSemiring R] (f g : SubsetAlg R s) : f * g = g * f := by
  ext S
  simp only [mul_coeff]
  refine Finset.sum_bij (fun T _ ↦ S \ T) (fun T _ ↦ mem_powerset.mpr sdiff_subset) ?_ ?_ ?_
  · intro T₁ h₁ T₂ h₂ h
    have h₁' := mem_powerset.mp h₁
    have h₂' := mem_powerset.mp h₂
    rw [← Finset.sdiff_sdiff_eq_self h₁', ← Finset.sdiff_sdiff_eq_self h₂', h]
  · intro T hT
    exact ⟨S \ T, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)⟩
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT), mul_comm]

private lemma mul_assoc_alg [CommSemiring R] (f g h : SubsetAlg R s) :
    (f * g) * h = f * (g * h) := by
  ext S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun p hp ↦ ?_) ?_ ?_ ?_
  · rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
    rw [mem_powerset] at h1 h2
    refine Finset.mem_sigma.mpr ⟨mem_powerset.mpr (h2.trans h1), mem_powerset.mpr ?_⟩
    exact sdiff_subset_sdiff h1 Subset.rfl
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨h1₁, h2₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨h1₂, h2₂⟩
    rw [mem_powerset] at h1₁ h2₁ h1₂ h2₂
    have h2eq : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hsdiff : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := by
      have := congrArg Sigma.snd heq
      simpa using this
    have h1eq : p₁.1 = p₂.1 := by
      rw [← sdiff_union_of_subset h2₁, ← sdiff_union_of_subset h2₂, hsdiff, h2eq]
    exact Sigma.ext h1eq (heq_of_eq h2eq)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    rw [mem_powerset] at hq1 hq2
    refine ⟨⟨q.1 ∪ q.2, q.1⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr
        ⟨mem_powerset.mpr (union_subset hq1 (hq2.trans sdiff_subset)),
         mem_powerset.mpr subset_union_left⟩
    · have hdisj : Disjoint q.1 q.2 := disjoint_sdiff_self_right.mono_right hq2
      refine Sigma.ext rfl ?_
      simp [union_sdiff_cancel_left hdisj]
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
    rw [mem_powerset] at h1 h2
    have hsub : (S \ p.2) \ (p.1 \ p.2) = S \ p.1 := by
      ext x
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨hxS, hxp2⟩, hnot⟩
        exact ⟨hxS, fun hxp1 ↦ hnot ⟨hxp1, hxp2⟩⟩
      · rintro ⟨hxS, hxp1⟩
        exact ⟨⟨hxS, fun hxp2 ↦ hxp1 (h2 hxp2)⟩, fun h ↦ hxp1 h.1⟩
    rw [hsub, mul_assoc]

private lemma one_mul_alg [CommSemiring R] (f : SubsetAlg R s) : 1 * f = f := by
  ext S
  simp [mul_coeff, one_coeff]

private lemma left_distrib_alg [CommSemiring R] (f g h : SubsetAlg R s) :
    f * (g + h) = f * g + f * h := by
  ext S
  simp [mul_coeff, mul_add, Finset.sum_add_distrib]

private instance [CommRing R] : CommRing (SubsetAlg R s) where
  mul_assoc := mul_assoc_alg
  one_mul := one_mul_alg
  mul_one f := by rw [mul_comm_alg, one_mul_alg]
  left_distrib := left_distrib_alg
  right_distrib f g h := by
    rw [mul_comm_alg, left_distrib_alg, mul_comm_alg h f, mul_comm_alg h g]
  zero_mul f := by ext S; simp [mul_coeff]
  mul_zero f := by ext S; simp [mul_coeff]
  mul_comm := mul_comm_alg

private instance [CommRing R] : Module R (SubsetAlg R s) where
  one_smul f := by ext S; simp
  mul_smul a b f := by ext S; simp [mul_assoc]
  smul_zero a := by ext S; simp
  smul_add a f g := by ext S; simp [mul_add]
  add_smul a b f := by ext S; simp [add_mul]
  zero_smul f := by ext S; simp

private lemma smul_mul_alg [CommRing R] (c : R) (f g : SubsetAlg R s) :
    (c • f) * g = c • (f * g) := by
  ext S
  simp [mul_coeff, Finset.mul_sum, mul_assoc]

private lemma mul_smul_alg [CommRing R] (c : R) (f g : SubsetAlg R s) :
    f * (c • g) = c • (f * g) := by
  rw [mul_comm, smul_mul_alg, mul_comm]

/-- Linear equivalence `SubsetAlg K s ≃ₗ[K] (Finset (Fin s) → K)`. -/
private def toFunLinearEquiv (K : Type*) [Field K] (s : ℕ) :
    SubsetAlg K s ≃ₗ[K] (Finset (Fin s) → K) where
  toFun f := f.coeff
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_eq (K : Type*) [Field K] (s : ℕ) :
    Module.finrank K (SubsetAlg K s) = 2 ^ s := by
  rw [(toFunLinearEquiv K s).finrank_eq, Module.finrank_pi, Fintype.card_finset, Fintype.card_fin]

/-- Entrywise ring homomorphism induced by `φ : R →+* R'`. -/
private def mapRingHom [CommRing R] [CommRing R'] (φ : R →+* R') :
    SubsetAlg R s →+* SubsetAlg R' s where
  toFun f := ⟨fun S ↦ φ (f.coeff S)⟩
  map_one' := by
    ext S
    simp only [one_coeff]
    split_ifs <;> simp
  map_mul' f g := by
    ext S
    simp [mul_coeff, map_sum, map_mul]
  map_zero' := by ext S; simp
  map_add' f g := by ext S; simp

@[simp]
private lemma mapRingHom_coeff [CommRing R] [CommRing R'] (φ : R →+* R') (f : SubsetAlg R s)
    (S : Finset (Fin s)) : (mapRingHom φ f).coeff S = φ (f.coeff S) := rfl

private lemma mapRingHom_smul [CommRing R] [CommRing R'] (φ : R →+* R') (c : R)
    (f : SubsetAlg R s) : mapRingHom φ (c • f) = φ c • mapRingHom φ f := by
  ext S; simp

/-- Linear (degree-1) element supported on singletons `{r}` with coefficients `v r`. -/
private def singletonElem [CommRing R] (v : Fin s → R) : SubsetAlg R s :=
  ⟨fun S ↦ ∑ r : Fin s, if S = {r} then v r else 0⟩

private lemma singletonElem_coeff [CommRing R] (v : Fin s → R) (S : Finset (Fin s)) :
    (singletonElem v).coeff S = ∑ r : Fin s, if S = {r} then v r else 0 := rfl

private lemma singletonElem_coeff_eq_zero [CommRing R] (v : Fin s → R) {S : Finset (Fin s)}
    (hS : S.card ≠ 1) : (singletonElem v).coeff S = 0 := by
  rw [singletonElem_coeff]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [ite_eq_right_iff]
  intro h
  exact False.elim (hS (by rw [h, card_singleton]))

private lemma singletonElem_coeff_singleton [CommRing R] (v : Fin s → R) (r : Fin s) :
    (singletonElem v).coeff {r} = v r := by
  rw [singletonElem_coeff]
  simp

private lemma mapRingHom_singletonElem [CommRing R] [CommRing R'] (φ : R →+* R')
    (v : Fin s → R) : mapRingHom φ (singletonElem v) = singletonElem (fun r ↦ φ (v r)) := by
  ext S
  simp only [mapRingHom_coeff, singletonElem_coeff, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

/-- In characteristic 2, every degree-1 element squares to zero. -/
private lemma singletonElem_mul_self [CommRing R] (h2 : ∀ r : R, r + r = 0) (v : Fin s → R) :
    singletonElem v * singletonElem v = 0 := by
  ext S
  rw [mul_coeff, zero_coeff]
  by_cases hcard : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have hsplit : ∑ T ∈ ({a, b} : Finset (Fin s)).powerset,
        (singletonElem v).coeff T * (singletonElem v).coeff ({a, b} \ T) =
        (singletonElem v).coeff {a} * (singletonElem v).coeff ({a, b} \ {a}) +
        (singletonElem v).coeff {b} * (singletonElem v).coeff ({a, b} \ {b}) := by
      have hsub : ({({a} : Finset (Fin s)), {b}} : Finset (Finset (Fin s))) ⊆
          ({a, b} : Finset (Fin s)).powerset := by
        intro T hT
        simp only [mem_insert, mem_singleton] at hT
        rcases hT with rfl | rfl <;> simp [mem_powerset]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair]
        intro h
        exact hab (Finset.singleton_injective h)
      · intro T hT hTnot
        by_cases hT1 : T.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hT1
          have hx : x ∈ ({a, b} : Finset (Fin s)) := mem_powerset.mp hT (mem_singleton_self x)
          simp only [mem_insert, mem_singleton] at hx hTnot
          rcases hx with rfl | rfl
          · exact False.elim (hTnot (Or.inl rfl))
          · exact False.elim (hTnot (Or.inr rfl))
        · rw [singletonElem_coeff_eq_zero v hT1, zero_mul]
    rw [hsplit]
    have ha : ({a, b} : Finset (Fin s)) \ {a} = {b} := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · exact False.elim (hne rfl)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hab.symm⟩
    have hb : ({a, b} : Finset (Fin s)) \ {b} = {a} := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · rfl
        · exact False.elim (hne rfl)
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [ha, hb, singletonElem_coeff_singleton, singletonElem_coeff_singleton, mul_comm (v b) (v a)]
    exact h2 _
  · refine Finset.sum_eq_zero fun T hT ↦ ?_
    by_cases hT1 : T.card = 1
    · have hS1 : (S \ T).card ≠ 1 := by
        intro h1
        have hsum := Finset.card_sdiff_add_card_eq_card (mem_powerset.mp hT)
        omega
      rw [singletonElem_coeff_eq_zero v hS1, mul_zero]
    · rw [singletonElem_coeff_eq_zero v hT1, zero_mul]

private lemma one_add_smul_mul_one_add_smul [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (v : Fin s → R) (c d : R) :
    (1 + c • singletonElem v) * (1 + d • singletonElem v) =
      1 + (c + d) • singletonElem v := by
  have hu2 : singletonElem v * singletonElem v = 0 := singletonElem_mul_self h2 v
  calc
    (1 + c • singletonElem v) * (1 + d • singletonElem v)
        = 1 + d • singletonElem v + c • singletonElem v +
            (c • singletonElem v) * (d • singletonElem v) := by ring
    _ = 1 + (c + d) • singletonElem v + (c * d) • (singletonElem v * singletonElem v) := by
          rw [smul_mul_alg, mul_smul_alg, smul_smul, add_smul]
          abel
    _ = 1 + (c + d) • singletonElem v := by rw [hu2, smul_zero, add_zero]

private lemma prod_one_add_coeff_eq_zero_of_card_lt [CommRing R] {ι : Type*}
    (D : Finset ι) (a : ι → R) (v : ι → Fin s → R) :
    ∀ S : Finset (Fin s), D.card < S.card →
      (∏ k ∈ D, (1 + a k • singletonElem (v k))).coeff S = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [Finset.prod_empty, one_coeff]
    have hne : S ≠ ∅ := (Finset.card_pos.mp hS).ne_empty
    simp [hne]
  | @insert k D hk ih =>
    intro S hS
    rw [Finset.prod_insert hk, mul_coeff]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [add_coeff, one_coeff, smul_coeff]
    by_cases hT0 : T = ∅
    · subst hT0
      rw [sdiff_empty]
      have hlt : D.card < S.card := by
        rw [Finset.card_insert_of_notMem hk] at hS; omega
      rw [ih S hlt, mul_zero]
    · by_cases hT1 : T.card = 1
      · have hlt : D.card < (S \ T).card := by
          have hsub := Finset.card_sdiff_add_card_eq_card (mem_powerset.mp hT)
          rw [Finset.card_insert_of_notMem hk] at hS
          omega
        rw [ih (S \ T) hlt, mul_zero]
      · simp [hT0, singletonElem_coeff_eq_zero (v k) hT1]

/-- Basis singleton element `e_r` (`1` at `{r}`, `0` elsewhere). -/
private def basisSingleton (R : Type*) [CommRing R] (r : Fin s) : SubsetAlg R s :=
  singletonElem (fun j ↦ if j = r then (1 : R) else 0)

private lemma basisSingleton_coeff [CommRing R] (r : Fin s) (S : Finset (Fin s)) :
    (basisSingleton R r).coeff S = if S = {r} then 1 else 0 := by
  simp only [basisSingleton, singletonElem_coeff]
  by_cases h : S = {r}
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h1 h2
    · subst h2; exact False.elim (h h1)
    · rfl
    · rfl

private lemma prod_one_add_basisSingleton_coeff [CommRing R] (b : Fin s → R)
    (A : Finset (Fin s)) :
    ∀ T : Finset (Fin s),
      (∏ r ∈ A, (1 + b r • basisSingleton R r)).coeff T =
        if T ⊆ A then ∏ r ∈ T, b r else 0 := by
  induction A using Finset.induction_on with
  | empty =>
    intro T
    simp only [Finset.prod_empty, one_coeff, subset_empty]
    split_ifs with h
    · subst h; simp
    · rfl
  | @insert r A hr ih =>
    intro T
    rw [Finset.prod_insert hr, mul_coeff]
    have hsplit : ∑ U ∈ T.powerset,
        (1 + b r • basisSingleton R r).coeff U *
          (∏ j ∈ A, (1 + b j • basisSingleton R j)).coeff (T \ U) =
        (∏ j ∈ A, (1 + b j • basisSingleton R j)).coeff T +
        (if r ∈ T then b r * (∏ j ∈ A, (1 + b j • basisSingleton R j)).coeff (T.erase r)
         else 0) := by
      have hterm : ∀ U ∈ T.powerset,
          (1 + b r • basisSingleton R r).coeff U *
            (∏ j ∈ A, (1 + b j • basisSingleton R j)).coeff (T \ U) =
          (if U = ∅ then (∏ j ∈ A, (1 + b j • basisSingleton R j)).coeff T else 0) +
          (if U = {r} then b r * (∏ j ∈ A, (1 + b j • basisSingleton R j)).coeff (T.erase r)
           else 0) := by
        intro U _
        rw [add_coeff, one_coeff, smul_coeff, basisSingleton_coeff]
        by_cases h0 : U = ∅
        · subst h0
          have hne : (∅ : Finset (Fin s)) ≠ {r} := (Finset.singleton_ne_empty r).symm
          simp [hne]
        · by_cases h1 : U = {r}
          · subst h1
            simp [h0, sdiff_singleton_eq_erase]
          · simp [h0, h1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · simp
      · by_cases hrT : r ∈ T
        · have hmem : ({r} : Finset (Fin s)) ∈ T.powerset :=
            mem_powerset.mpr (singleton_subset_iff.mpr hrT)
          simp [hrT, hmem]
        · have hnot : ({r} : Finset (Fin s)) ∉ T.powerset := by
            rw [mem_powerset, singleton_subset_iff]; exact hrT
          simp [hrT, hnot]
    rw [hsplit, ih T, ih (T.erase r)]
    by_cases hrT : r ∈ T
    · have hnotA : ¬ T ⊆ A := fun h ↦ hr (h hrT)
      have hsub_iff : T.erase r ⊆ A ↔ T ⊆ insert r A := by
        constructor
        · intro h x hx
          by_cases hxr : x = r
          · subst hxr; exact mem_insert_self x A
          · exact mem_insert_of_mem (h (mem_erase.mpr ⟨hxr, hx⟩))
        · intro h x hx
          rcases mem_erase.mp hx with ⟨hxr, hxT⟩
          rcases mem_insert.mp (h hxT) with rfl | hxA
          · exact False.elim (hxr rfl)
          · exact hxA
      by_cases hsub : T ⊆ insert r A
      · simp [hnotA, hrT, hsub_iff.mpr hsub, hsub, Finset.mul_prod_erase T b hrT]
      · simp [hnotA, hrT, mt hsub_iff.mp hsub, hsub]
    · have hsub_iff : T ⊆ A ↔ T ⊆ insert r A := by
        constructor
        · exact fun h ↦ h.trans (subset_insert r A)
        · intro h x hx
          rcases mem_insert.mp (h hx) with rfl | hxA
          · exact False.elim (hrT hx)
          · exact hxA
      by_cases hsub : T ⊆ insert r A
      · simp [hrT, hsub_iff.mpr hsub, hsub]
      · simp [hrT, mt hsub_iff.mp hsub, hsub]

end SubsetAlg

end SubsetAlg

/-! ### 2. Alon–Jin–Sudakov Helly-type theorem for Hamming balls -/

section AlonJinSudakov

variable {ι α : Type*}

private lemma mvPoly_X_add_X_ne_zero {σ : Type*} {a b : σ} (hab : a ≠ b) :
    (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial σ (ZMod 2)) ≠ 0 := by
  classical
  intro h
  have hev := congrArg (MvPolynomial.eval (fun s : σ ↦ if s = a then (1 : ZMod 2) else 0)) h
  simp [hab.symm] at hev

/-- **Skew Alon–Jin–Sudakov cardinality bound**: if `x, y : Fin m → (ι → α)` satisfy
`t < hammingDist (x i) (y i)` for every `i` and `hammingDist (x j) (y i) ≤ t` for every `j < i`,
then `m ≤ 2 ^ (t + 1)`. -/
theorem card_le_two_pow_of_skew_hammingDist [Fintype ι] [DecidableEq α]
    {m t : ℕ} {x y : Fin m → (ι → α)}
    (hdiag : ∀ i : Fin m, t < hammingDist (x i) (y i))
    (hskew : ∀ i j : Fin m, j < i → hammingDist (x j) (y i) ≤ t) :
    m ≤ 2 ^ (t + 1) := by
  classical
  set s := t + 1
  -- Finite set of symbols actually appearing in `x` and `y`.
  let F : Finset α :=
    Finset.univ.biUnion fun i : Fin m ↦
      Finset.univ.image (x i) ∪ Finset.univ.image (y i)
  have hx_mem : ∀ i k, x i k ∈ F := fun i k ↦
    Finset.mem_biUnion.mpr ⟨i, mem_univ i, mem_union_left _ (mem_image_of_mem _ (mem_univ k))⟩
  have hy_mem : ∀ i k, y i k ∈ F := fun i k ↦
    Finset.mem_biUnion.mpr ⟨i, mem_univ i, mem_union_right _ (mem_image_of_mem _ (mem_univ k))⟩
  let R := MvPolynomial ((Fin s × ι) ⊕ ↥F) (ZMod 2)
  let K := FractionRing R
  have h2R : ∀ r : R, r + r = 0 := fun r ↦ by
    have h2 : (2 : R) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      have hC := congrArg (MvPolynomial.C (σ := (Fin s × ι) ⊕ ↥F)) h2z
      simpa [map_ofNat, map_zero] using hC
    calc r + r = 2 * r := by ring
      _ = 0 := by rw [h2, zero_mul]
  let ιK : R →+* K := algebraMap R K
  have hιK_inj : Function.Injective ιK := IsFractionRing.injective R K
  let vR : ι → Fin s → R := fun k r ↦ MvPolynomial.X (Sum.inl (r, k))
  let cR : ↥F → R := fun a ↦ MvPolynomial.X (Sum.inr a)
  let UR : Fin m → SubsetAlg R s := fun j ↦
    ∏ k : ι, (1 + cR ⟨x j k, hx_mem j k⟩ • SubsetAlg.singletonElem (vR k))
  let WR : Fin m → SubsetAlg R s := fun i ↦
    ∏ k : ι, (1 + cR ⟨y i k, hy_mem i k⟩ • SubsetAlg.singletonElem (vR k))
  have hprod : ∀ i j : Fin m,
      UR j * WR i =
        ∏ k ∈ Finset.univ.filter (fun k : ι ↦ x j k ≠ y i k),
          (1 + (cR ⟨x j k, hx_mem j k⟩ + cR ⟨y i k, hy_mem i k⟩) •
            SubsetAlg.singletonElem (vR k)) := by
    intro i j
    dsimp only [UR, WR]
    rw [← Finset.prod_mul_distrib]
    have hstep : ∀ k : ι,
        (1 + cR ⟨x j k, hx_mem j k⟩ • SubsetAlg.singletonElem (vR k)) *
        (1 + cR ⟨y i k, hy_mem i k⟩ • SubsetAlg.singletonElem (vR k)) =
          1 + (cR ⟨x j k, hx_mem j k⟩ + cR ⟨y i k, hy_mem i k⟩) •
            SubsetAlg.singletonElem (vR k) := fun k ↦
      SubsetAlg.one_add_smul_mul_one_add_smul h2R (vR k) _ _
    simp_rw [hstep]
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) ?_
    intro k _ hnot
    simp only [Finset.mem_filter, mem_univ, true_and, not_not] at hnot
    have heq : (⟨x j k, hx_mem j k⟩ : ↥F) = ⟨y i k, hy_mem i k⟩ := Subtype.ext hnot
    rw [heq, h2R, zero_smul, add_zero]
  have hzero : ∀ i j : Fin m, j < i → (UR j * WR i).coeff Finset.univ = 0 := by
    intro i j hji
    rw [hprod i j]
    apply SubsetAlg.prod_one_add_coeff_eq_zero_of_card_lt
    have hcard : (Finset.univ.filter (fun k : ι ↦ x j k ≠ y i k)).card =
        hammingDist (x j) (y i) := rfl
    rw [hcard, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (hskew i j hji)
  have hnz : ∀ i : Fin m, (UR i * WR i).coeff Finset.univ ≠ 0 := by
    intro i
    rw [hprod i i]
    set D : Finset ι := Finset.univ.filter (fun k : ι ↦ x i k ≠ y i k)
    have hsD : s ≤ D.card := hdiag i
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hsD
    have hcard_eq : Fintype.card (Fin s) = Fintype.card ↥S₀ := by
      rw [Fintype.card_fin, Fintype.card_coe, hS₀card]
    let e : Fin s ≃ ↥S₀ := Fintype.equivOfCardEq hcard_eq
    let f₀ : Fin s → ι := fun r ↦ (e r).1
    have hf₀_inj : Function.Injective f₀ := fun r₁ r₂ h ↦ e.injective (Subtype.ext h)
    have hf₀_mem : ∀ r : Fin s, f₀ r ∈ D := fun r ↦ hS₀sub (e r).2
    let φ : R →+* MvPolynomial ↥F (ZMod 2) :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun z ↦
        match z with
        | Sum.inl (r, k) => if k = f₀ r then (1 : MvPolynomial ↥F (ZMod 2)) else 0
        | Sum.inr a => MvPolynomial.X a)
    have hφ_c : ∀ a : ↥F, φ (cR a) = MvPolynomial.X a := fun a ↦
      MvPolynomial.eval₂Hom_X' MvPolynomial.C _ (Sum.inr a)
    have hφ_v : ∀ k r, φ (vR k r) = if k = f₀ r then 1 else 0 := fun k r ↦
      MvPolynomial.eval₂Hom_X' MvPolynomial.C _ (Sum.inl (r, k))
    have hmap : SubsetAlg.mapRingHom φ
        (∏ k ∈ D, (1 + (cR ⟨x i k, hx_mem i k⟩ + cR ⟨y i k, hy_mem i k⟩) •
          SubsetAlg.singletonElem (vR k))) =
        ∏ r : Fin s, (1 + ((MvPolynomial.X (⟨x i (f₀ r), hx_mem i (f₀ r)⟩ : ↥F) +
          MvPolynomial.X (⟨y i (f₀ r), hy_mem i (f₀ r)⟩ : ↥F)) : MvPolynomial ↥F (ZMod 2)) •
            SubsetAlg.basisSingleton (MvPolynomial ↥F (ZMod 2)) r) := by
      rw [map_prod]
      have himg_sub : Finset.univ.image f₀ ⊆ D := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
        exact hf₀_mem r
      rw [← Finset.prod_subset himg_sub]
      · rw [Finset.prod_image (fun r₁ _ r₂ _ h ↦ hf₀_inj h)]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [map_add, map_one, SubsetAlg.mapRingHom_smul, map_add, hφ_c, hφ_c,
          SubsetAlg.mapRingHom_singletonElem]
        congr 2
        refine SubsetAlg.ext fun S ↦ ?_
        simp only [SubsetAlg.basisSingleton, SubsetAlg.singletonElem_coeff, hφ_v]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjr : j = r
        · subst hjr; simp
        · have hne : f₀ r ≠ f₀ j := fun h ↦ hjr (hf₀_inj h.symm)
          simp [hjr, hne]
      · intro k hkD hkNot
        rw [map_add, map_one, SubsetAlg.mapRingHom_smul, SubsetAlg.mapRingHom_singletonElem]
        have hzero_v : SubsetAlg.singletonElem (fun r ↦ φ (vR k r)) = 0 := by
          refine SubsetAlg.ext fun S ↦ ?_
          simp only [SubsetAlg.singletonElem_coeff, SubsetAlg.zero_coeff, hφ_v]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : k ≠ f₀ r := fun h ↦ hkNot (Finset.mem_image.mpr ⟨r, mem_univ r, h.symm⟩)
          simp [hne]
        rw [hzero_v, smul_zero, add_zero]
    intro hEq
    have h0 : φ ((∏ k ∈ D, (1 + (cR ⟨x i k, hx_mem i k⟩ + cR ⟨y i k, hy_mem i k⟩) •
        SubsetAlg.singletonElem (vR k))).coeff Finset.univ) = 0 := by
      rw [hEq, map_zero]
    rw [← SubsetAlg.mapRingHom_coeff, hmap,
      SubsetAlg.prod_one_add_basisSingleton_coeff] at h0
    simp only [Subset.rfl, ↓reduceIte] at h0
    have hprod_ne : ∏ r : Fin s,
        (MvPolynomial.X (⟨x i (f₀ r), hx_mem i (f₀ r)⟩ : ↥F) +
          MvPolynomial.X (⟨y i (f₀ r), hy_mem i (f₀ r)⟩ : ↥F) : MvPolynomial ↥F (ZMod 2)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
      have hne : (⟨x i (f₀ r), hx_mem i (f₀ r)⟩ : ↥F) ≠ ⟨y i (f₀ r), hy_mem i (f₀ r)⟩ := by
        intro heq
        have hxy := (Finset.mem_filter.mp (hf₀_mem r)).2
        exact hxy (congrArg Subtype.val heq)
      exact mvPoly_X_add_X_ne_zero hne
    exact hprod_ne h0
  -- Lift `UR`, `WR` to `SubsetAlg K s` and prove `LinearIndependent K UK`.
  let UK : Fin m → SubsetAlg K s := fun j ↦ SubsetAlg.mapRingHom ιK (UR j)
  let WK : Fin m → SubsetAlg K s := fun i ↦ SubsetAlg.mapRingHom ιK (WR i)
  have hlin : LinearIndependent K UK := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hnot
    push Not at hnot
    let supp := Finset.univ.filter (fun j : Fin m ↦ a j ≠ 0)
    have hsupp : supp.Nonempty := by
      rcases hnot with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let i := supp.max' hsupp
    have hi_mem : i ∈ supp := Finset.max'_mem supp hsupp
    have hai : a i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hmul0 : (∑ j : Fin m, a j • UK j) * WK i = 0 := by rw [ha, zero_mul]
    have hcoeff0 : ((∑ j : Fin m, a j • UK j) * WK i).coeff Finset.univ = 0 := by
      rw [hmul0, SubsetAlg.zero_coeff]
    rw [Finset.sum_mul] at hcoeff0
    have hsum_coeff : (∑ j : Fin m, (a j • UK j) * WK i).coeff Finset.univ =
        ∑ j : Fin m, a j * (UK j * WK i).coeff Finset.univ := by
      have hadd : ∀ (S : Finset (Fin m)) (f : Fin m → SubsetAlg K s),
          (∑ j ∈ S, f j).coeff Finset.univ = ∑ j ∈ S, (f j).coeff Finset.univ := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj,
            SubsetAlg.add_coeff, ih]
      rw [hadd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SubsetAlg.smul_mul_alg, SubsetAlg.smul_coeff, smul_eq_mul]
    rw [hsum_coeff] at hcoeff0
    have hsingle : ∑ j : Fin m, a j * (UK j * WK i).coeff Finset.univ =
        a i * (UK i * WK i).coeff Finset.univ := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ False.elim (h (mem_univ i)))
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have h0 : (UK j * WK i).coeff Finset.univ = 0 := by
          dsimp only [UK, WK]
          rw [← map_mul, SubsetAlg.mapRingHom_coeff, hzero i j hlt, map_zero]
        rw [h0, mul_zero]
      · have haj : a j = 0 := by
          by_contra hne
          have hle : j ≤ i := Finset.le_max' supp j (Finset.mem_filter.mpr ⟨mem_univ j, hne⟩)
          exact not_lt_of_ge hle hgt
        rw [haj, zero_mul]
    rw [hsingle] at hcoeff0
    have hdiag_ne : (UK i * WK i).coeff Finset.univ ≠ 0 := by
      dsimp only [UK, WK]
      rw [← map_mul, SubsetAlg.mapRingHom_coeff]
      intro h
      exact hnz i (hιK_inj (by rw [h, map_zero]))
    exact mul_ne_zero hai hdiag_ne hcoeff0
  have : Module.Finite K (SubsetAlg K s) :=
    Module.Finite.equiv (SubsetAlg.toFunLinearEquiv K s).symm
  have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, SubsetAlg.finrank_eq K s] at hle
  exact hle

/-- **Alon–Jin–Sudakov Helly-type theorem for Hamming balls** (pointwise form, arbitrary alphabet):
for any finite set `S` of centers in `ι → α` and any radius `t`, there is a subset `T ⊆ S` with
`T.card ≤ 2 ^ (t + 1)` defining the exact same intersection of radius-`t` Hamming balls. -/
theorem exists_subset_card_le_two_pow_hammingDist_le_iff [Fintype ι] [DecidableEq α]
    (t : ℕ) (S : Finset (ι → α)) :
    ∃ T ⊆ S, T.card ≤ 2 ^ (t + 1) ∧
      ∀ z : ι → α, (∀ x ∈ T, hammingDist z x ≤ t) ↔ ∀ x ∈ S, hammingDist z x ≤ t := by
  classical
  let ℱ := S.powerset.filter fun T ↦
    ∀ z : ι → α, (∀ x ∈ T, hammingDist z x ≤ t) → ∀ x ∈ S, hammingDist z x ≤ t
  have hS_mem : S ∈ ℱ := Finset.mem_filter.mpr ⟨mem_powerset_self S, fun _ h ↦ h⟩
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image ℱ Finset.card ⟨S, hS_mem⟩
  rcases Finset.mem_filter.mp hT_mem with ⟨hT_sub_pow, hT_cov⟩
  have hT_sub : T ⊆ S := mem_powerset.mp hT_sub_pow
  refine ⟨T, hT_sub, ?_, fun z ↦ ⟨hT_cov z, fun hz x hx ↦ hz x (hT_sub hx)⟩⟩
  have hwit : ∀ u ∈ T, ∃ y : ι → α,
      t < hammingDist u y ∧ ∀ v ∈ T, v ≠ u → hammingDist v y ≤ t := by
    intro u hu
    by_contra hno
    push Not at hno
    have herase_mem : T.erase u ∈ ℱ := by
      refine Finset.mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset u T).trans hT_sub), ?_⟩
      intro z hz
      refine hT_cov z fun v hv ↦ ?_
      by_cases hvu : v = u
      · subst hvu
        by_contra hgt
        push Not at hgt
        rw [hammingDist_comm] at hgt
        obtain ⟨w, hwT, hwu, hwt⟩ := hno z hgt
        have hle := hz w (mem_erase.mpr ⟨hwu, hwT⟩)
        rw [hammingDist_comm] at hle
        omega
      · exact hz v (mem_erase.mpr ⟨hvu, hv⟩)
    have hle := hT_min (T.erase u) herase_mem
    have hlt := Finset.card_erase_lt_of_mem hu
    omega
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let x : Fin T.card → (ι → α) := fun i ↦ (e i).1
  let y : Fin T.card → (ι → α) := fun i ↦ (hwit (e i).1 (e i).2).choose
  have hdiag : ∀ i : Fin T.card, t < hammingDist (x i) (y i) := fun i ↦
    (hwit (e i).1 (e i).2).choose_spec.1
  have hskew : ∀ i j : Fin T.card, j < i → hammingDist (x j) (y i) ≤ t := fun i j hji ↦
    (hwit (e i).1 (e i).2).choose_spec.2 (e j).1 (e j).2
      (fun h ↦ (ne_of_lt hji) (e.injective (Subtype.ext h)))
  exact card_le_two_pow_of_skew_hammingDist hdiag hskew

/-- **Alon–Jin–Sudakov Helly-type theorem for `TauCeti.hammingBall`**: any finite family `S` of
centers in `ι → α` admits a subfamily `T ⊆ S` with `T.card ≤ 2 ^ (t + 1)` having the same
intersection of closed Hamming balls `TauCeti.hammingBall x t`. -/
theorem exists_subset_card_le_two_pow_biInter_hammingBall [Fintype ι] [Fintype α] [DecidableEq α]
    (t : ℕ) (S : Finset (ι → α)) :
    ∃ T ⊆ S, T.card ≤ 2 ^ (t + 1) ∧
      (⋂ x ∈ S, (hammingBall x t : Set (ι → α))) =
        ⋂ x ∈ T, (hammingBall x t : Set (ι → α)) := by
  obtain ⟨T, hTS, hcard, hiff⟩ := exists_subset_card_le_two_pow_hammingDist_le_iff t S
  refine ⟨T, hTS, hcard, ?_⟩
  ext z
  simp only [Set.mem_iInter, Finset.mem_coe, mem_hammingBall]
  simpa only [hammingDist_comm] using (hiff z).symm

end AlonJinSudakov

/-! ### 3. Tightness witnesses at `t = 0` and `t = 1` -/

section Witnesses

/-- Tightness witness at `t = 0` on `Fin 2 → Bool`: the two centers `00, 11` have empty
radius-`0` ball intersection, whereas every proper subset has nonempty intersection. -/
theorem hammingHelly_tight_zero_fin_two :
    ∃ S : Finset (Fin 2 → Bool), S.card = 2 ^ (0 + 1) ∧
      (∀ T ⊆ S, (∀ z : Fin 2 → Bool,
        (∀ x ∈ T, hammingDist z x ≤ 0) ↔ ∀ x ∈ S, hammingDist z x ≤ 0) → T = S) := by
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  let x₁ : Fin 2 → Bool := fun _ ↦ true
  have hne : x₀ ≠ x₁ := by
    intro h
    have := congrFun h 0
    simp [x₀, x₁] at this
  refine ⟨{x₀, x₁}, by rw [Finset.card_pair hne]; norm_num, ?_⟩
  intro T hTS hiff
  refine Finset.Subset.antisymm hTS fun x hx ↦ ?_
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · by_contra hnot
    have hT_sub : T ⊆ {x₁} := by
      intro w hw
      have := hTS hw
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl
      · exact False.elim (hnot hw)
      · rfl
    have h1 : ∀ w ∈ T, hammingDist x₁ w ≤ 0 := fun w hw ↦ by
      rw [mem_singleton.mp (hT_sub hw), hammingDist_self]
    have h2 := (hiff x₁).mp h1 x₀ (mem_insert_self _ _)
    have : hammingDist x₁ x₀ = 0 := Nat.eq_zero_of_le_zero h2
    exact hne (hammingDist_eq_zero.mp this).symm
  · by_contra hnot
    have hT_sub : T ⊆ {x₀} := by
      intro w hw
      have := hTS hw
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl
      · rfl
      · exact False.elim (hnot hw)
    have h1 : ∀ w ∈ T, hammingDist x₀ w ≤ 0 := fun w hw ↦ by
      rw [mem_singleton.mp (hT_sub hw), hammingDist_self]
    have h2 := (hiff x₀).mp h1 x₁ (mem_insert_of_mem (mem_singleton_self _))
    have : hammingDist x₀ x₁ = 0 := Nat.eq_zero_of_le_zero h2
    exact hne (hammingDist_eq_zero.mp this)

/-- Tightness witness at `t = 1` on `Fin 3 → Bool`: the `4 = 2 ^ (1 + 1)` even-weight words have
empty radius-`1` ball intersection, and no proper subset shares that intersection. -/
theorem hammingHelly_tight_one_fin_three :
    ∃ S : Finset (Fin 3 → Bool), S.card = 2 ^ (1 + 1) ∧
      (∀ T ⊆ S, (∀ z : Fin 3 → Bool,
        (∀ x ∈ T, hammingDist z x ≤ 1) ↔ ∀ x ∈ S, hammingDist z x ≤ 1) → T = S) := by
  let S : Finset (Fin 3 → Bool) :=
    Finset.univ.filter fun x ↦ (Finset.univ.filter fun k : Fin 3 ↦ x k = true).card % 2 = 0
  have hScard : S.card = 2 ^ (1 + 1) := by decide
  refine ⟨S, hScard, ?_⟩
  intro T hTS hiff
  refine Finset.Subset.antisymm hTS fun x hx ↦ ?_
  by_contra hnot
  let y : Fin 3 → Bool := fun k ↦ !(x k)
  have hxy : hammingDist y x = 3 := by
    simp [hammingDist, y]
  have hyT : ∀ w ∈ T, hammingDist y w ≤ 1 := by
    intro w hw
    have hwS : w ∈ S := hTS hw
    have hwx : w ≠ x := fun h ↦ hnot (h ▸ hw)
    have hdw : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ hammingDist u v := by decide
    have h2 : 2 ≤ hammingDist x w := hdw x hx w hwS hwx.symm
    have hsum : hammingDist y w + hammingDist x w = 3 := by
      have hdisj : Disjoint
          (Finset.univ.filter fun k : Fin 3 ↦ y k ≠ w k)
          (Finset.univ.filter fun k : Fin 3 ↦ x k ≠ w k) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 h2
        cases hxk : x k <;> cases hwk : w k <;> simp [y, hxk, hwk] at h1 h2
      have hunion :
          (Finset.univ.filter fun k : Fin 3 ↦ y k ≠ w k) ∪
          (Finset.univ.filter fun k : Fin 3 ↦ x k ≠ w k) = Finset.univ := by
        ext k
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        cases hxk : x k <;> cases hwk : w k <;> simp [y, hxk]
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard.symm
    omega
  have hyx := (hiff y).mp hyT x hx
  omega

end Witnesses

end TauCeti
