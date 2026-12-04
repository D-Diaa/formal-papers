/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Coherent Mod-`r^m` Bott-Twisted Chern Towers and `p`-adic Inverse-Limit Descent

Under standard Lean axioms, this module formalizes coherent mod-`r^(m+1)` Bott-twisted Chern
towers into inverse systems of `ZMod (r^(m+1))`-modules, prime-to-`r` cyclotomic
restriction/corestriction transfer on `r`-primary cokernels, Adams-eigenspace and Moore-Bockstein
factorial `(2i)!` cokernel bounds, and topological/Nakayama inverse-limit lifting to `lim_m H_m`,
together with concrete `3`-adic (`ℤ_3` / `ZMod (3^(m+1))`) and `5`-adic (`ℤ_5` / `ZMod (5^(m+1))`)
realizations.

## Main definitions

* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.coprimeNsmulEquiv` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.coprimeCokernelEquiv`:
  invertibility of prime-to-`r` scalar multiplication `d • ·` on `r`-primary groups and cokernels.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.TransferHom` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.IsCyclotomicTransfer`:
  restriction/corestriction transfer pairs satisfying `cor ∘ res = d • id`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.ModPowTower`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.TowerLimit`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.IsNakayamaModTower`:
  projective towers `{H_m, π_m}`, their inverse limits `lim_m H_m`, and the Nakayama mod-`r`
  transition condition.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.ChernTowerHom`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.IsCoherentChernTower`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.chernLimitHom`: coherent
  Chern towers `{c^(m) : K ->+ H_m}` and their induced map `c_∞ : K ->+ lim_m H_m`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.ProjectiveChernHom`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.IsCoherentProjChern`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.projChernLimitHom`:
  projective-source Chern towers `{c^(m) : K_m ->+ H_m}` between inverse systems of finite groups.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.HasCokernelAnnihilator`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.HasFactorialCokernel`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.IsAdamsIntertwiner`:
  cokernel annihilation predicates and Adams weight-`i` intertwining homomorphisms.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.zmodPowTower` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.padicIntToTowerLimit`:
  the standard `ZMod (r^(m+1))` tower and the canonical homomorphism `ℤ_[p] ->+ lim_m ZMod (p^m)`.

## Main results

* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.zmod_nsmul_eq_zero`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.transfer_cokernel_descent`,
  and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.transfer_factorial_descent`:
  prime-to-`r` cyclotomic transfer descends cokernel annihilation from `c'` down to `c`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.adamsEigen_factorial_coker`
  and `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.moore_level_one_factorial`:
  Adams-eigenspace and Moore-Bockstein `(2i)!` cokernel control at level `m = 1`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.nakayama_factorial_limit`
  and `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.uniform_factorial_limit`:
  inverse-limit lifting from a finite group `K` proving `(2i)! • lim_m H_m ⊆ im(c_∞)`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.proj_nakayama_mem_limit` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.proj_uniform_mem_limit`:
  projective-source Nakayama/König inverse-limit lifting across towers of finite groups.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.padicThree_chern_descent` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent.padicFive_chern_descent`:
  concrete `3`-adic and `5`-adic instantiations over `ℤ_[3]` / `ZMod (3^(m+1))` and `ℤ_[5]` /
  `ZMod (5^(m+1))`.

## References

* W. Browder (1978), *Algebraic K-theory with coefficients Z/p*, Lecture Notes in Mathematics
  **657**, Springer, pp. 40--84.
* C. Kratzer (1980), *λ-structure en K-théorie algébrique*, J. Pure Appl. Algebra **18**,
  pp. 201--219.
* C. Soulé (1979), *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55**, pp. 251--295, §§II--III.

## Tags

étale Chern classes, Nakayama lemma, inverse limits, cyclotomic transfer, Adams operations
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent

open PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy

universe u v w

/-! ### 1. Prime-to-`r` Cyclotomic Transfer and Invertibility on `r`-Primary Cokernels -/

/-- Every `ZMod n`-module is annihilated as an additive group by `n`. -/
theorem zmod_nsmul_eq_zero {A : Type u} [AddCommGroup A] {n : ℕ} [Module (ZMod n) A] (x : A) :
    n • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n) n x, ZMod.natCast_self, zero_smul]

/-- Bézout inversion identity for `d • ·` on an `r^m`-torsion additive commutative group when
`Nat.Coprime d r`. -/
theorem bezout_zsmul_nsmul_id {A : Type u} [AddCommGroup A] {d r m : ℕ}
    (hA : ∀ x : A, (r ^ m) • x = 0) (hd : Nat.Coprime d r) (x : A) :
    (d.gcdA (r ^ m)) • (d • x) = x ∧ d • ((d.gcdA (r ^ m)) • x) = x := by
  have hcop : Nat.Coprime d (r ^ m) := hd.pow_right m
  have hgcd : (d.gcd (r ^ m) : ℤ) = 1 := by
    rw [hcop.gcd_eq_one]
    rfl
  have hbez : (1 : ℤ) = (d : ℤ) * d.gcdA (r ^ m) + ((r ^ m : ℕ) : ℤ) * d.gcdB (r ^ m) := by
    rw [← hgcd]
    exact Nat.gcd_eq_gcd_ab d (r ^ m)
  have hrm0 : ∀ y : A, ((r ^ m : ℕ) : ℤ) • y = 0 := by
    intro y
    rw [natCast_zsmul]
    exact hA y
  have hmain : ((d : ℤ) * d.gcdA (r ^ m)) • x = x := by
    have hkill : (((r ^ m : ℕ) : ℤ) * d.gcdB (r ^ m)) • x = 0 := by
      rw [mul_comm (((r ^ m : ℕ) : ℤ)), mul_smul, hrm0, smul_zero]
    calc
      ((d : ℤ) * d.gcdA (r ^ m)) • x
          = ((d : ℤ) * d.gcdA (r ^ m)) • x + (((r ^ m : ℕ) : ℤ) * d.gcdB (r ^ m)) • x := by
            rw [hkill, add_zero]
      _ = ((d : ℤ) * d.gcdA (r ^ m) + ((r ^ m : ℕ) : ℤ) * d.gcdB (r ^ m)) • x :=
            (add_smul _ _ x).symm
      _ = (1 : ℤ) • x := by rw [← hbez]
      _ = x := one_zsmul x
  constructor
  · rw [← natCast_zsmul, smul_smul, mul_comm (d.gcdA (r ^ m)), hmain]
  · rw [← natCast_zsmul, smul_smul, hmain]

/-- When `Nat.Coprime d r` and `A` is annihilated by `r ^ m`, scalar multiplication by `d` is an
additive automorphism `A ≃+ A`. -/
@[expose] def coprimeNsmulEquiv {A : Type u} [AddCommGroup A] {d r m : ℕ}
    (hA : ∀ x : A, (r ^ m) • x = 0) (hd : Nat.Coprime d r) : A ≃+ A where
  toFun := nsmulAddMonoidHom d
  invFun := zsmulAddGroupHom (d.gcdA (r ^ m))
  left_inv x := (bezout_zsmul_nsmul_id hA hd x).1
  right_inv x := (bezout_zsmul_nsmul_id hA hd x).2
  map_add' x y := smul_add d x y

/-- Prime-to-`r` scalar multiplication `d • ·` is an additive automorphism on the cokernel
`H ⧸ c.range` of any homomorphism `c : K ->+ H` into an `r^m`-torsion group `H`. -/
@[expose] def coprimeCokernelEquiv {K : Type u} {H : Type v} [AddCommGroup K] [AddCommGroup H]
    (c : K →+ H) {d r m : ℕ} (hH : ∀ y : H, (r ^ m) • y = 0) (hd : Nat.Coprime d r) :
    (H ⧸ c.range) ≃+ (H ⧸ c.range) :=
  coprimeNsmulEquiv (m := m) (r := r) (d := d) (by
    intro q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective c.range q
    rw [← map_nsmul, hH y, map_zero]) hd

/-- Predicate stating that `N` annihilates the cokernel `H ⧸ c.range`, i.e., `N • y ∈ c.range`
for every `y : H`. -/
@[expose] def HasCokernelAnnihilator {K : Type u} {H : Type v} [AddCommGroup K] [AddCommGroup H]
    (c : K →+ H) (N : ℕ) : Prop :=
  ∀ y : H, N • y ∈ c.range

/-- Predicate stating that `(2 * i)!` annihilates the cokernel of `c : K ->+ H`. -/
@[expose] def HasFactorialCokernel {K : Type u} {H : Type v} [AddCommGroup K] [AddCommGroup H]
    (c : K →+ H) (i : ℕ) : Prop :=
  HasCokernelAnnihilator c (2 * i).factorial

/-- If `N` annihilates `coker(c : K ->+ H)` and `Nat.Coprime N r` on an `r^m`-torsion target `H`,
then `c` is surjective. -/
theorem surjective_of_coprime_ann {K : Type u} {H : Type v}
    [AddCommGroup K] [AddCommGroup H] {c : K →+ H} {N r m : ℕ}
    (hH : ∀ y : H, (r ^ m) • y = 0) (hcop : Nat.Coprime N r)
    (hann : HasCokernelAnnihilator c N) :
    Function.Surjective c := by
  intro y
  let e := coprimeCokernelEquiv c hH hcop
  have hq0 : QuotientAddGroup.mk' c.range y = 0 := by
    apply e.injective
    rw [map_zero]
    change N • QuotientAddGroup.mk' c.range y = 0
    rw [← map_nsmul]
    have hk := QuotientAddGroup.ker_mk' c.range
    rw [← AddMonoidHom.mem_ker, hk]
    exact hann y
  have hk := QuotientAddGroup.ker_mk' c.range
  rw [← AddMonoidHom.mem_range, ← hk, AddMonoidHom.mem_ker]
  exact hq0

/-- Restriction and corestriction homomorphism data between base pair `(K, H)` and extension pair
`(K', H')`. -/
@[ext] structure TransferHom (K : Type u) (H : Type v) (K' : Type w) (H' : Type*)
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup K'] [AddCommGroup H'] where
  /-- Source restriction `K ->+ K'`. -/
  resK : K →+ K'
  /-- Source corestriction / norm `K' ->+ K`. -/
  corK : K' →+ K
  /-- Target restriction `H ->+ H'`. -/
  resH : H →+ H'
  /-- Target corestriction / trace `H' ->+ H`. -/
  corH : H' →+ H

/-- Degree-`d` cyclotomic transfer compatibility: `res` and `cor` commute with `c, c'` and
satisfy `cor_H ∘ res_H = d • id_H`. -/
@[expose] def IsCyclotomicTransfer {K : Type u} {H : Type v} {K' : Type w} {H' : Type*}
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup K'] [AddCommGroup H']
    (T : TransferHom K H K' H') (c : K →+ H) (c' : K' →+ H') (d : ℕ) : Prop :=
  T.resH.comp c = c'.comp T.resK ∧
    T.corH.comp c' = c.comp T.corK ∧
    ∀ y : H, T.corH (T.resH y) = d • y

/-- Prime-to-`r` cyclotomic transfer descends `N`-annihilation of `coker(c')` to `N`-annihilation
of `coker(c)` whenever `H` is `r^m`-torsion and `Nat.Coprime d r`. -/
theorem transfer_cokernel_descent {K : Type u} {H : Type v} {K' : Type w} {H' : Type*}
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup K'] [AddCommGroup H']
    {T : TransferHom K H K' H'} {c : K →+ H} {c' : K' →+ H'} {d r m N : ℕ}
    (hT : IsCyclotomicTransfer T c c' d) (hH : ∀ y : H, (r ^ m) • y = 0)
    (hd : Nat.Coprime d r) (hc' : HasCokernelAnnihilator c' N) :
    HasCokernelAnnihilator c N := by
  intro y
  rcases hc' (T.resH y) with ⟨k', hk'⟩
  have hcor : c (T.corK k') = d • (N • y) := by
    have hcomm := DFunLike.congr_fun hT.2.1 k'
    change T.corH (c' k') = c (T.corK k') at hcomm
    rw [← hcomm, hk', map_nsmul, hT.2.2 y, ← mul_smul, mul_comm, mul_smul]
  have hq0 : QuotientAddGroup.mk' c.range (N • y) = 0 := by
    apply (coprimeCokernelEquiv c hH hd).injective
    rw [map_zero]
    change d • QuotientAddGroup.mk' c.range (N • y) = 0
    rw [← map_nsmul, ← hcor]
    have hk := QuotientAddGroup.ker_mk' c.range
    rw [← AddMonoidHom.mem_ker, hk]
    exact ⟨T.corK k', rfl⟩
  have hk := QuotientAddGroup.ker_mk' c.range
  rw [← hk, AddMonoidHom.mem_ker]
  exact hq0

/-- Specialization of `transfer_cokernel_descent` to `(2 * i)!`-torsion cokernels. -/
theorem transfer_factorial_descent {K : Type u} {H : Type v} {K' : Type w} {H' : Type*}
    [AddCommGroup K] [AddCommGroup H] [AddCommGroup K'] [AddCommGroup H']
    {T : TransferHom K H K' H'} {c : K →+ H} {c' : K' →+ H'} {d r m i : ℕ}
    (hT : IsCyclotomicTransfer T c c' d) (hH : ∀ y : H, (r ^ m) • y = 0)
    (hd : Nat.Coprime d r) (hc' : HasFactorialCokernel c' i) :
    HasFactorialCokernel c i :=
  transfer_cokernel_descent hT hH hd hc'

/-! ### 2. Adams-Eigenspace and Moore-Bockstein `(2i)!` Cokernel Control -/

/-- Intertwining condition `c (ψ x) = (k ^ i) • c x` for an Adams-type endomorphism `ψ : K ->+ K`
of weight `i` at multiplier `k`. -/
@[expose] def IsAdamsIntertwiner {K : Type u} {H : Type v} [AddCommGroup K] [AddCommGroup H]
    (ψ : K →+ K) (c : K →+ H) (k i : ℕ) : Prop :=
  ∀ x : K, c (ψ x) = (k ^ i) • c x

/-- Whenever an Adams-compatible section or spherical Hurewicz map `s : H ->+ K` satisfies
`c (s y) = d • y` for a divisor `d ∣ (2 * i)!`, the cokernel of `c` is `(2 * i)!`-torsion, and
`ψ ∘ s` scales `c (s y)` by `k ^ i`. -/
theorem adamsEigen_factorial_coker {K : Type u} {H : Type v} [AddCommGroup K] [AddCommGroup H]
    {ψ : K →+ K} {c : K →+ H} {s : H →+ K} {k i d : ℕ}
    (hψ : IsAdamsIntertwiner ψ c k i) (hd : d ∣ (2 * i).factorial)
    (hs : ∀ y : H, c (s y) = d • y) :
    HasFactorialCokernel c i ∧ ∀ y : H, c (ψ (s y)) = (k ^ i * d) • y := by
  rcases hd with ⟨q, hq⟩
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨q • s y, ?_⟩
    rw [map_nsmul, hs y, ← mul_smul, mul_comm, ← hq]
  · intro y
    rw [hψ (s y), hs y, mul_smul]

/-- Bridge from `ModMooreHomotopy`: on a torsion-free abelian Moore chain complex `M` whose odd
homology `H_{2i-3}(M)[r^∞]` (`2 ≤ i`) has bounded exponent `r ^ e` dividing `d₁`, any integral
class map `cInt : K ->+ H_{2i-2}(M)` with `d₀`-torsion cokernel such that `d₀ * d₁ ∣ (2 * i)!`
induces a mod-`r^(m+1)` map with `(2 * i)!`-torsion cokernel. -/
theorem moore_level_factorial_coker {K : Type u} {C : ℕ → Type v}
    [AddCommGroup K] [∀ n, AddCommGroup (C n)] [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (r : ℕ) [NeZero r] {i e d₀ d₁ : ℕ} (hi : 2 ≤ i)
    (hexp : HasBoundedPrimaryExponent (MooreHomology M (2 * i - 3)) r e)
    (cInt : K →+ MooreHomology M (2 * i - 2))
    (hcInt : HasCokernelAnnihilator cInt d₀)
    (hre : r ^ e ∣ d₁) (hdvd : d₀ * d₁ ∣ (2 * i).factorial) (m : ℕ) :
    HasFactorialCokernel ((modReductionHom M (r ^ (m + 1)) (2 * i - 2)).comp cInt) i := by
  intro ξ
  rcases hre with ⟨u, hu⟩
  rcases hdvd with ⟨v, hv⟩
  have hmem := (evenDegree_mem_range_nsmul M hM r hi hexp (m + 1) ξ).2
  rcases hmem with ⟨c₀, hc₀⟩
  rcases hcInt (u • c₀) with ⟨x, hx⟩
  refine ⟨v • x, ?_⟩
  change modReductionHom M (r ^ (m + 1)) (2 * i - 2) (cInt (v • x)) = (2 * i).factorial • ξ
  rw [map_nsmul, hx, map_nsmul, map_nsmul, map_nsmul, hc₀, ← mul_smul, ← mul_smul, ← mul_smul]
  have hmul : v * d₀ * u * r ^ e = (2 * i).factorial := by
    rw [hv, hu]
    ac_rfl
  rw [hmul]

/-- Level-`1` (`m = 0`) specialization when `H_{2i-3}(M)[r^∞]` vanishes (`e = 0`): any integral
Chern/Hurewicz map `cInt : K ->+ H_{2i-2}(M)` with `(2 * i)!`-torsion cokernel induces a mod-`r`
map `K ->+ H_{2i-2}(M, ZMod r)` with `(2 * i)!`-torsion cokernel. -/
theorem moore_level_one_factorial {K : Type u} {C : ℕ → Type v}
    [AddCommGroup K] [∀ n, AddCommGroup (C n)] [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (r : ℕ) [NeZero r] {i : ℕ} (hi : 2 ≤ i)
    (hexp : HasBoundedPrimaryExponent (MooreHomology M (2 * i - 3)) r 0)
    (cInt : K →+ MooreHomology M (2 * i - 2))
    (hcInt : HasFactorialCokernel cInt i) :
    HasFactorialCokernel ((modReductionHom M r (2 * i - 2)).comp cInt) i := by
  have h1 : r ^ 1 = r := pow_one r
  have h := moore_level_factorial_coker M hM r hi hexp cInt hcInt
    (d₁ := 1) ⟨1, by rw [pow_zero, mul_one]⟩ ⟨1, by rw [mul_one, mul_one]⟩ 0
  rwa [h1] at h

/-! ### 3. Projective Mod-`r^(m+1)` Towers, Coherent Chern Towers, and Inverse Limits -/

/-- Inverse system `{H_m, π_m}_{m : ℕ}` of additive commutative groups with transition
homomorphisms `proj m : H (m + 1) ->+ H m`. -/
@[ext] structure ModPowTower (H : ℕ → Type v) [∀ m, AddCommGroup (H m)] where
  /-- Transition homomorphism `π_m : H (m + 1) ->+ H m`. -/
  proj : ∀ m : ℕ, H (m + 1) →+ H m

/-- Iterated transition homomorphism `H m ->+ H 0` from level `m` down to the base mod-`r` level
`0`. -/
@[expose] def projToBase {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) : ∀ m : ℕ, H m →+ H 0
  | 0 => AddMonoidHom.id (H 0)
  | m + 1 => (projToBase P m).comp (P.proj m)

@[simp]
theorem projToBase_zero {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (y : H 0) : projToBase P 0 y = y :=
  rfl

@[simp]
theorem projToBase_succ {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (m : ℕ) (y : H (m + 1)) :
    projToBase P (m + 1) y = projToBase P m (P.proj m y) :=
  rfl

/-- Inverse-limit subgroup `{x ∈ Π m, H m | ∀ m, π_m (x_{m+1}) = x_m}` of coherent threads. -/
@[expose] def towerLimitSubgroup {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) : AddSubgroup (∀ m : ℕ, H m) where
  carrier := {x : ∀ m : ℕ, H m | ∀ m : ℕ, P.proj m (x (m + 1)) = x m}
  zero_mem' m := map_zero (P.proj m)
  add_mem' := by
    intro x y hx hy m
    change P.proj m (x (m + 1) + y (m + 1)) = x m + y m
    rw [map_add, hx m, hy m]
  neg_mem' := by
    intro x hx m
    change P.proj m (-x (m + 1)) = -x m
    rw [map_neg, hx m]

/-- Projective limit `lim_m H_m` of an inverse system `P : ModPowTower H`. -/
@[expose] def TowerLimit {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) : Type v :=
  ↥(towerLimitSubgroup P)

/-- Additive commutative group structure on `TowerLimit P`. -/
instance instAddCommGroupTowerLimit {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) : AddCommGroup (TowerLimit P) :=
  (towerLimitSubgroup P).toAddCommGroup

/-- Level-`m` evaluation homomorphism `lim_k H_k ->+ H m`. -/
@[expose] def towerLimitEval {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (m : ℕ) : TowerLimit P →+ H m where
  toFun x := x.1 m
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem proj_towerLimitEval {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (m : ℕ) (x : TowerLimit P) :
    P.proj m (towerLimitEval P (m + 1) x) = towerLimitEval P m x :=
  x.2 m

/-- Nakayama mod-`r` tower condition on `P : ModPowTower H`: level `m` is `r^(m+1)`-torsion,
`π_m` induces a surjective mod-`r` transition `H_{m+1} / r ->+ H_m / r`, and
`ker(π_m) ≤ r • H_{m+1}` (so `π_m mod r` is an isomorphism). -/
@[expose] def IsNakayamaModTower {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (r : ℕ) : Prop :=
  (∀ m : ℕ, ∀ y : H m, (r ^ (m + 1)) • y = 0) ∧
    (∀ m : ℕ, Function.Surjective (modQuotientMap r (P.proj m))) ∧
    ∀ m : ℕ, (P.proj m).ker ≤ nsmulSubgroup (H (m + 1)) r

/-- Family of levelwise Bott-twisted Chern homomorphisms `{c^(m) : K ->+ H_m}_{m : ℕ}`. -/
@[ext] structure ChernTowerHom (K : Type u) (H : ℕ → Type v)
    [AddCommGroup K] [∀ m, AddCommGroup (H m)] where
  /-- Level-`m` homomorphism `c^(m) : K ->+ H m`. -/
  hom : ∀ m : ℕ, K →+ H m

/-- Coherence condition `π_m ∘ c^(m+1) = c^(m)` across all levels `m : ℕ`. -/
@[expose] def IsCoherentChernTower {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (c : ChernTowerHom K H) : Prop :=
  ∀ m : ℕ, (P.proj m).comp (c.hom (m + 1)) = c.hom m

theorem projToBase_comp_chern {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [∀ m, AddCommGroup (H m)]
    {P : ModPowTower H} {c : ChernTowerHom K H} (hc : IsCoherentChernTower P c) :
    ∀ m : ℕ, (projToBase P m).comp (c.hom m) = c.hom 0
  | 0 => rfl
  | m + 1 => by
    ext x
    change projToBase P m (P.proj m (c.hom (m + 1) x)) = c.hom 0 x
    have hstep : P.proj m (c.hom (m + 1) x) = c.hom m x := DFunLike.congr_fun (hc m) x
    rw [hstep]
    exact DFunLike.congr_fun (projToBase_comp_chern hc m) x

/-- Induced inverse-limit Chern homomorphism `c_∞ : K ->+ lim_m H_m`. -/
@[expose] def chernLimitHom {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (c : ChernTowerHom K H) (hc : IsCoherentChernTower P c) :
    K →+ TowerLimit P where
  toFun x := ⟨fun m => c.hom m x, fun m => DFunLike.congr_fun (hc m) x⟩
  map_zero' := by
    apply Subtype.ext
    ext m
    exact map_zero (c.hom m)
  map_add' x y := by
    apply Subtype.ext
    ext m
    exact map_add (c.hom m) x y

@[simp]
theorem towerLimitEval_chernLimitHom {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (c : ChernTowerHom K H) (hc : IsCoherentChernTower P c)
    (m : ℕ) (x : K) :
    towerLimitEval P m (chernLimitHom P c hc x) = c.hom m x :=
  rfl

/-- Projective morphism `{c^(m) : K_m ->+ H_m}_{m : ℕ}` between two towers. -/
@[ext] structure ProjectiveChernHom (K_seq : ℕ → Type u) (H : ℕ → Type v)
    [∀ m, AddCommGroup (K_seq m)] [∀ m, AddCommGroup (H m)] where
  /-- Level-`m` homomorphism `K_seq m ->+ H m`. -/
  hom : ∀ m : ℕ, K_seq m →+ H m

/-- Coherence `PH.proj m ∘ c^(m+1) = c^(m) ∘ PK.proj m` between two projective towers. -/
@[expose] def IsCoherentProjChern {K_seq : ℕ → Type u} {H : ℕ → Type v}
    [∀ m, AddCommGroup (K_seq m)] [∀ m, AddCommGroup (H m)]
    (PK : ModPowTower K_seq) (PH : ModPowTower H)
    (c : ProjectiveChernHom K_seq H) : Prop :=
  ∀ m : ℕ, (PH.proj m).comp (c.hom (m + 1)) = (c.hom m).comp (PK.proj m)

/-- Induced inverse-limit homomorphism `lim_m K_m ->+ lim_m H_m`. -/
@[expose] def projChernLimitHom {K_seq : ℕ → Type u} {H : ℕ → Type v}
    [∀ m, AddCommGroup (K_seq m)] [∀ m, AddCommGroup (H m)]
    (PK : ModPowTower K_seq) (PH : ModPowTower H)
    (c : ProjectiveChernHom K_seq H) (hc : IsCoherentProjChern PK PH c) :
    TowerLimit PK →+ TowerLimit PH where
  toFun x := ⟨fun m => c.hom m (x.1 m), fun m => by
    have hcomm := DFunLike.congr_fun (hc m) (x.1 (m + 1))
    change PH.proj m (c.hom (m + 1) (x.1 (m + 1))) = c.hom m (PK.proj m (x.1 (m + 1))) at hcomm
    rw [hcomm, x.2 m]⟩
  map_zero' := by
    apply Subtype.ext
    ext m
    exact map_zero (c.hom m)
  map_add' x y := by
    apply Subtype.ext
    ext m
    exact map_add (c.hom m) (x.1 m) (y.1 m)

/-! ### 4. Nakayama Level Surjectivity and König Inverse-Limit Lifting -/

private theorem surjective_of_mod_surjective {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] {f : A →+ B} {r : ℕ}
    (hf_mod : Function.Surjective (modQuotientMap r f)) :
    ∀ k : ℕ, ∀ b : B, ∃ a : A, ∃ rem : B, b = f a + (r ^ k) • rem
  | 0, b => ⟨0, b, by rw [map_zero, zero_add, pow_zero, one_smul]⟩
  | k + 1, b => by
    rcases surjective_of_mod_surjective hf_mod k b with ⟨a₀, rem₀, hb₀⟩
    obtain ⟨qa, hqa⟩ := hf_mod (modQuotientMk B r rem₀)
    obtain ⟨a₁, rfl⟩ := modQuotientMk_surjective A r qa
    rw [modQuotientMap_mk] at hqa
    have hsub : modQuotientMk B r (rem₀ - f a₁) = 0 := by
      rw [map_sub, hqa, sub_self]
    rcases (modQuotientMk_eq_zero_iff).mp hsub with ⟨rem₁, hrem₁⟩
    refine ⟨a₀ + (r ^ k) • a₁, rem₁, ?_⟩
    have hrem₀ : rem₀ = f a₁ + r • rem₁ := eq_add_of_sub_eq' hrem₁.symm
    rw [hb₀, hrem₀, smul_add, map_add, map_nsmul, add_assoc, ← mul_smul, ← pow_succ]

/-- Nakayama lemma for `r^n`-torsion groups: any `f : A ->+ B` whose mod-`r` reduction
`A / r A ->+ B / r B` is surjective is itself surjective whenever `B` is `r^n`-torsion. -/
theorem surjective_of_modQuotient {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] {f : A →+ B} {r n : ℕ}
    (hB : ∀ b : B, (r ^ n) • b = 0)
    (hf_mod : Function.Surjective (modQuotientMap r f)) :
    Function.Surjective f := by
  intro b
  rcases surjective_of_mod_surjective hf_mod n b with ⟨a, rem, hb⟩
  exact ⟨a, by rw [hb, hB rem, add_zero]⟩

/-- Every Nakayama mod-`r` tower has surjective transitions `π_m` and base-projection kernel
`ker(projToBase P m) ≤ r • H_m`. -/
theorem nakayama_proj_surj_ker {H : ℕ → Type v} [∀ m, AddCommGroup (H m)]
    {P : ModPowTower H} {r : ℕ} (hP : IsNakayamaModTower P r) :
    (∀ m : ℕ, Function.Surjective (P.proj m)) ∧
      ∀ m : ℕ, (projToBase P m).ker ≤ nsmulSubgroup (H m) r := by
  have hsurj : ∀ m : ℕ, Function.Surjective (P.proj m) := fun m =>
    surjective_of_modQuotient (hP.1 m) (hP.2.1 m)
  refine ⟨hsurj, ?_⟩
  intro m
  induction m with
  | zero =>
    intro y hy
    change y = 0 at hy
    rw [hy]
    exact ⟨0, smul_zero r⟩
  | succ k ih =>
    intro y hy
    have hk_mem : P.proj k y ∈ (projToBase P k).ker := hy
    rcases ih hk_mem with ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := hsurj k z
    have hker : y - r • w ∈ (P.proj k).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hz, sub_self]
    rcases hP.2.2 k hker with ⟨v, hv⟩
    refine ⟨w + v, ?_⟩
    rw [smul_add, hv, add_sub_cancel]

/-- In a Nakayama mod-`r` tower, if a coherent Chern tower `c` is surjective at the base mod-`r`
level `0`, then `c.hom m : K ->+ H m` is surjective at every level `m : ℕ`. -/
theorem nakayama_chern_level_surj {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [∀ m, AddCommGroup (H m)]
    {P : ModPowTower H} {r : ℕ} (hP : IsNakayamaModTower P r)
    {c : ChernTowerHom K H} (hc : IsCoherentChernTower P c)
    (hc0 : Function.Surjective (c.hom 0)) (m : ℕ) :
    Function.Surjective (c.hom m) := by
  apply surjective_of_modQuotient (hP.1 m)
  intro qy
  obtain ⟨y, rfl⟩ := modQuotientMk_surjective (H m) r qy
  obtain ⟨x, hx⟩ := hc0 (projToBase P m y)
  refine ⟨modQuotientMk K r x, ?_⟩
  rw [modQuotientMap_mk]
  have hker : y - c.hom m x ∈ (projToBase P m).ker := by
    rw [AddMonoidHom.mem_ker, map_sub]
    have hcomp := DFunLike.congr_fun (projToBase_comp_chern hc m) x
    change projToBase P m (c.hom m x) = c.hom 0 x at hcomp
    rw [hcomp, hx, sub_self]
  rcases (nakayama_proj_surj_ker hP).2 m hker with ⟨z, hz⟩
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  have hneg : c.hom m x - y = r • (-z) := by
    rw [smul_neg, hz, neg_sub]
  rw [modQuotientMk_eq_zero_iff]
  exact ⟨-z, hneg.symm⟩

private def ReachableFrom {F : ℕ → Type w} (τ : ∀ m : ℕ, F (m + 1) → F m) :
    ∀ (m _d : ℕ), F m → Prop
  | _, 0, _ => True
  | m, d + 1, x => ∃ y : F (m + 1), τ m y = x ∧ ReachableFrom τ (m + 1) d y

private theorem reachableFrom_pred {F : ℕ → Type w} (τ : ∀ m : ℕ, F (m + 1) → F m) :
    ∀ {d m : ℕ} {x : F m}, ReachableFrom τ m (d + 1) x → ReachableFrom τ m d x
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨y, rfl, hy⟩ => ⟨y, rfl, reachableFrom_pred τ hy⟩

private theorem reachableFrom_of_le {F : ℕ → Type w} (τ : ∀ m : ℕ, F (m + 1) → F m)
    {m d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {x : F m} (hx : ReachableFrom τ m d₂ x) :
    ReachableFrom τ m d₁ x := by
  induction hle with
  | refl => exact hx
  | step _ ih => exact ih (reachableFrom_pred τ hx)

private theorem exists_reachableFrom {F : ℕ → Type w} [∀ m, Nonempty (F m)]
    (τ : ∀ m : ℕ, F (m + 1) → F m) :
    ∀ (d m : ℕ), ∃ x : F m, ReachableFrom τ m d x
  | 0, m =>
    let ⟨x⟩ := (inferInstance : Nonempty (F m))
    ⟨x, trivial⟩
  | d + 1, m => by
    obtain ⟨y, hy⟩ := exists_reachableFrom τ d (m + 1)
    exact ⟨τ m y, y, rfl, hy⟩

private theorem exists_all_reachable_zero {F : ℕ → Type w}
    [∀ m, Finite (F m)] [∀ m, Nonempty (F m)]
    (τ : ∀ m : ℕ, F (m + 1) → F m) :
    ∃ x : F 0, ∀ d : ℕ, ReachableFrom τ 0 d x := by
  classical
  by_contra hnone
  have hbad : ∀ x : F 0, ∃ d : ℕ, ¬ ReachableFrom τ 0 d x := by
    intro x
    by_contra hx
    apply hnone
    refine ⟨x, fun d => ?_⟩
    by_contra hnd
    exact hx ⟨d, hnd⟩
  rcases nonempty_fintype (F 0) with ⟨instFin⟩
  let f : F 0 → ℕ := fun x => Classical.choose (hbad x)
  let D : ℕ := (@Finset.univ (F 0) instFin).sup f
  obtain ⟨x, hxD⟩ := exists_reachableFrom τ D 0
  have hle : f x ≤ D := Finset.le_sup (@Finset.mem_univ (F 0) instFin x)
  exact Classical.choose_spec (hbad x) (reachableFrom_of_le τ hle hxD)

private theorem exists_step_all_reachable {F : ℕ → Type w} [∀ m, Finite (F m)]
    (τ : ∀ m : ℕ, F (m + 1) → F m) {m : ℕ} {x : F m}
    (hx : ∀ d : ℕ, ReachableFrom τ m d x) :
    ∃ y : F (m + 1), τ m y = x ∧ ∀ d : ℕ, ReachableFrom τ (m + 1) d y := by
  classical
  by_contra hnone
  have hbad : ∀ y : F (m + 1), τ m y = x → ∃ d : ℕ, ¬ ReachableFrom τ (m + 1) d y := by
    intro y hy
    by_contra hall
    apply hnone
    refine ⟨y, hy, fun d => ?_⟩
    by_contra hnd
    exact hall ⟨d, hnd⟩
  rcases nonempty_fintype (F (m + 1)) with ⟨instFin⟩
  let g : F (m + 1) → ℕ := fun y =>
    if hy : τ m y = x then Classical.choose (hbad y hy) else 0
  let D : ℕ := (@Finset.univ (F (m + 1)) instFin).sup g
  rcases hx (D + 1) with ⟨y, hyx, hyD⟩
  have hle : Classical.choose (hbad y hyx) ≤ D := by
    have hgy : g y = Classical.choose (hbad y hyx) := by
      simp only [g, hyx, ↓reduceDIte]
    rw [← hgy]
    exact Finset.le_sup (@Finset.mem_univ (F (m + 1)) instFin y)
  exact Classical.choose_spec (hbad y hyx) (reachableFrom_of_le τ hle hyD)

/-- König's inverse-limit nonemptiness theorem for projective towers of nonempty finite sets. -/
theorem finite_projective_nonempty {F : ℕ → Type w}
    [∀ m, Finite (F m)] [∀ m, Nonempty (F m)]
    (τ : ∀ m : ℕ, F (m + 1) → F m) :
    ∃ s : ∀ m : ℕ, F m, ∀ m : ℕ, τ m (s (m + 1)) = s m := by
  let seq : ∀ m : ℕ, {x : F m // ∀ d : ℕ, ReachableFrom τ m d x} :=
    Nat.rec
      ⟨Classical.choose (exists_all_reachable_zero τ),
        Classical.choose_spec (exists_all_reachable_zero τ)⟩
      (fun m prev =>
        ⟨Classical.choose (exists_step_all_reachable τ prev.2),
          (Classical.choose_spec (exists_step_all_reachable τ prev.2)).2⟩)
  refine ⟨fun m => (seq m).1, fun m => ?_⟩
  exact (Classical.choose_spec (exists_step_all_reachable τ (seq m).2)).1

/-- Uniform inverse-limit lifting from a finite group `K`: if every level `c.hom m` has
`(2 * i)!`-torsion cokernel, then `(2 * i)! • lim_m H_m ⊆ im(c_∞)`. -/
theorem uniform_factorial_limit {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [Finite K] [∀ m, AddCommGroup (H m)]
    (P : ModPowTower H) (c : ChernTowerHom K H) (hc : IsCoherentChernTower P c) {i : ℕ}
    (hfac : ∀ m : ℕ, HasFactorialCokernel (c.hom m) i) (x : TowerLimit P) :
    (2 * i).factorial • x ∈ (chernLimitHom P c hc).range := by
  let F : ℕ → Type u := fun m => {k : K // c.hom m k = (2 * i).factorial • x.1 m}
  have hfin : ∀ m : ℕ, Finite (F m) := fun _ => Subtype.finite
  have hne : ∀ m : ℕ, Nonempty (F m) := fun m => by
    rcases hfac m (x.1 m) with ⟨k, hk⟩
    exact ⟨⟨k, hk⟩⟩
  let τ : ∀ m : ℕ, F (m + 1) → F m := fun m z =>
    ⟨z.1, by
      have hcomm := DFunLike.congr_fun (hc m) z.1
      change P.proj m (c.hom (m + 1) z.1) = c.hom m z.1 at hcomm
      rw [← hcomm, z.2, map_nsmul, x.2 m]⟩
  obtain ⟨s, hs⟩ := finite_projective_nonempty τ
  refine ⟨(s 0).1, ?_⟩
  apply Subtype.ext
  ext m
  have hconst : ∀ m : ℕ, (s m).1 = (s 0).1 := by
    intro m
    induction m with
    | zero => rfl
    | succ n ih =>
      have hstep : (τ n (s (n + 1))).1 = (s n).1 := congrArg Subtype.val (hs n)
      exact hstep.trans ih
  rw [← hconst m]
  exact (s m).2

/-- Nakayama inverse-limit lifting from a finite group `K` (`Nat.Coprime (2 * i)! r`): when
`P` is a Nakayama mod-`r` tower and `c.hom 0` has `(2 * i)!`-torsion cokernel, `chernLimitHom`
is surjective and `(2 * i)! • lim_m H_m ⊆ im(c_∞)`. -/
theorem nakayama_factorial_limit {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [Finite K] [∀ m, AddCommGroup (H m)]
    {P : ModPowTower H} {r i : ℕ} (hP : IsNakayamaModTower P r)
    {c : ChernTowerHom K H} (hc : IsCoherentChernTower P c)
    (hcop : Nat.Coprime (2 * i).factorial r)
    (hc0 : HasFactorialCokernel (c.hom 0) i) :
    Function.Surjective (chernLimitHom P c hc) ∧
      ∀ x : TowerLimit P, (2 * i).factorial • x ∈ (chernLimitHom P c hc).range := by
  have hsurj0 : Function.Surjective (c.hom 0) :=
    surjective_of_coprime_ann (hP.1 0) hcop hc0
  have hsurj_all : ∀ m : ℕ, Function.Surjective (c.hom m) :=
    nakayama_chern_level_surj hP hc hsurj0
  have hlim : Function.Surjective (chernLimitHom P c hc) := by
    intro x
    let F : ℕ → Type u := fun m => {k : K // c.hom m k = x.1 m}
    have hfin : ∀ m : ℕ, Finite (F m) := fun _ => Subtype.finite
    have hne : ∀ m : ℕ, Nonempty (F m) := fun m => by
      obtain ⟨k, hk⟩ := hsurj_all m (x.1 m)
      exact ⟨⟨k, hk⟩⟩
    let τ : ∀ m : ℕ, F (m + 1) → F m := fun m z =>
      ⟨z.1, by
        have hcomm := DFunLike.congr_fun (hc m) z.1
        change P.proj m (c.hom (m + 1) z.1) = c.hom m z.1 at hcomm
        rw [← hcomm, z.2, x.2 m]⟩
    obtain ⟨s, hs⟩ := finite_projective_nonempty τ
    refine ⟨(s 0).1, ?_⟩
    apply Subtype.ext
    ext m
    have hconst : ∀ m : ℕ, (s m).1 = (s 0).1 := by
      intro m
      induction m with
      | zero => rfl
      | succ n ih =>
        have hstep : (τ n (s (n + 1))).1 = (s n).1 := congrArg Subtype.val (hs n)
        exact hstep.trans ih
    rw [← hconst m]
    exact (s m).2
  exact ⟨hlim, fun x => hlim ((2 * i).factorial • x)⟩

/-- Projective-tower König lifting: for coherent maps `c_m : K_m ->+ H_m` between towers with
finite `K_m` whose cokernels are `(2 * i)!`-torsion at every level, `(2 * i)! • lim_m H_m` lies
in the image of `projChernLimitHom`. -/
theorem proj_uniform_mem_limit {K_seq : ℕ → Type u} {H : ℕ → Type v}
    [∀ m, AddCommGroup (K_seq m)] [∀ m, Finite (K_seq m)] [∀ m, AddCommGroup (H m)]
    (PK : ModPowTower K_seq) (PH : ModPowTower H)
    (c : ProjectiveChernHom K_seq H) (hc : IsCoherentProjChern PK PH c) {i : ℕ}
    (hfac : ∀ m : ℕ, HasFactorialCokernel (c.hom m) i) (x : TowerLimit PH) :
    (2 * i).factorial • x ∈ (projChernLimitHom PK PH c hc).range := by
  let F : ℕ → Type u := fun m => {k : K_seq m // c.hom m k = (2 * i).factorial • x.1 m}
  have hfin : ∀ m : ℕ, Finite (F m) := fun _ => Subtype.finite
  have hne : ∀ m : ℕ, Nonempty (F m) := fun m => by
    rcases hfac m (x.1 m) with ⟨k, hk⟩
    exact ⟨⟨k, hk⟩⟩
  let τ : ∀ m : ℕ, F (m + 1) → F m := fun m z =>
    ⟨PK.proj m z.1, by
      have hcomm := DFunLike.congr_fun (hc m) z.1
      change PH.proj m (c.hom (m + 1) z.1) = c.hom m (PK.proj m z.1) at hcomm
      rw [← hcomm, z.2, map_nsmul, x.2 m]⟩
  obtain ⟨s, hs⟩ := finite_projective_nonempty τ
  let kLim : TowerLimit PK := ⟨fun m => (s m).1, fun m => congrArg Subtype.val (hs m)⟩
  refine ⟨kLim, ?_⟩
  apply Subtype.ext
  ext m
  exact (s m).2

/-- Projective-tower Nakayama lifting (`Nat.Coprime (2 * i)! r`): if `PK` has surjective
transitions, `PH` is a Nakayama mod-`r` tower, and `c.hom 0` has `(2 * i)!`-torsion cokernel,
then `projChernLimitHom` is surjective and `(2 * i)! • lim_m H_m ⊆ im(projChernLimitHom)`. -/
theorem proj_nakayama_mem_limit {K_seq : ℕ → Type u} {H : ℕ → Type v}
    [∀ m, AddCommGroup (K_seq m)] [∀ m, Finite (K_seq m)] [∀ m, AddCommGroup (H m)]
    (PK : ModPowTower K_seq) (hPK : ∀ m : ℕ, Function.Surjective (PK.proj m))
    {PH : ModPowTower H} {r i : ℕ} (hPH : IsNakayamaModTower PH r)
    (c : ProjectiveChernHom K_seq H) (hc : IsCoherentProjChern PK PH c)
    (hcop : Nat.Coprime (2 * i).factorial r)
    (hc0 : HasFactorialCokernel (c.hom 0) i) :
    Function.Surjective (projChernLimitHom PK PH c hc) ∧
      ∀ x : TowerLimit PH, (2 * i).factorial • x ∈ (projChernLimitHom PK PH c hc).range := by
  have hsurj_base : ∀ m : ℕ, Function.Surjective (projToBase PK m) := by
    intro m
    induction m with
    | zero => exact Function.surjective_id
    | succ n ih => exact ih.comp (hPK n)
  have hcomm_base :
      ∀ m : ℕ, (projToBase PH m).comp (c.hom m) = (c.hom 0).comp (projToBase PK m) := by
    intro m
    induction m with
    | zero => rfl
    | succ n ih =>
      ext k
      change projToBase PH n (PH.proj n (c.hom (n + 1) k)) =
        c.hom 0 (projToBase PK n (PK.proj n k))
      have hstep := DFunLike.congr_fun (hc n) k
      change PH.proj n (c.hom (n + 1) k) = c.hom n (PK.proj n k) at hstep
      rw [hstep]
      exact DFunLike.congr_fun ih (PK.proj n k)
  have hsurj0 : Function.Surjective (c.hom 0) :=
    surjective_of_coprime_ann (hPH.1 0) hcop hc0
  have hsurj_all : ∀ m : ℕ, Function.Surjective (c.hom m) := by
    intro m
    apply surjective_of_modQuotient (hPH.1 m)
    intro qy
    obtain ⟨y, rfl⟩ := modQuotientMk_surjective (H m) r qy
    obtain ⟨k0, hk0⟩ := hsurj0 (projToBase PH m y)
    obtain ⟨km, hkm⟩ := hsurj_base m k0
    refine ⟨modQuotientMk (K_seq m) r km, ?_⟩
    rw [modQuotientMap_mk]
    have hker : y - c.hom m km ∈ (projToBase PH m).ker := by
      rw [AddMonoidHom.mem_ker, map_sub]
      have hc_eq := DFunLike.congr_fun (hcomm_base m) km
      change projToBase PH m (c.hom m km) = c.hom 0 (projToBase PK m km) at hc_eq
      rw [hc_eq, hkm, hk0, sub_self]
    rcases (nakayama_proj_surj_ker hPH).2 m hker with ⟨z, hz⟩
    apply eq_of_sub_eq_zero
    rw [← map_sub, modQuotientMk_eq_zero_iff]
    refine ⟨-z, ?_⟩
    rw [smul_neg, hz, neg_sub]
  have hlim : Function.Surjective (projChernLimitHom PK PH c hc) := by
    intro x
    let F : ℕ → Type u := fun m => {k : K_seq m // c.hom m k = x.1 m}
    have hfin : ∀ m : ℕ, Finite (F m) := fun _ => Subtype.finite
    have hne : ∀ m : ℕ, Nonempty (F m) := fun m => by
      obtain ⟨k, hk⟩ := hsurj_all m (x.1 m)
      exact ⟨⟨k, hk⟩⟩
    let τ : ∀ m : ℕ, F (m + 1) → F m := fun m z =>
      ⟨PK.proj m z.1, by
        have hcomm := DFunLike.congr_fun (hc m) z.1
        change PH.proj m (c.hom (m + 1) z.1) = c.hom m (PK.proj m z.1) at hcomm
        rw [← hcomm, z.2, x.2 m]⟩
    obtain ⟨s, hs⟩ := finite_projective_nonempty τ
    refine ⟨⟨fun m => (s m).1, fun m => congrArg Subtype.val (hs m)⟩, ?_⟩
    apply Subtype.ext
    ext m
    exact (s m).2
  exact ⟨hlim, fun x => hlim ((2 * i).factorial • x)⟩

/-! ### 5. Concrete `3`-adic (`ℤ_3` / `ZMod 3^m`) and `5`-adic (`ℤ_5` / `ZMod 5^m`) Realizations -/

/-- Canonical projective tower `{ZMod (r^(m+1)), castHom}_{m : ℕ}` of mod-`r^(m+1)` rings. -/
@[expose] def zmodPowTower (r : ℕ) : ModPowTower (fun m => ZMod (r ^ (m + 1))) where
  proj m :=
    (ZMod.castHom (pow_dvd_pow r (Nat.le_succ (m + 1))) (ZMod (r ^ (m + 1)))).toAddMonoidHom

/-- `zmodPowTower r` satisfies `IsNakayamaModTower` for every `r : ℕ`. -/
theorem isNakayama_zmodPowTower (r : ℕ) : IsNakayamaModTower (zmodPowTower r) r := by
  refine ⟨?_, ?_, ?_⟩
  · intro m y
    exact zmod_nsmul_eq_zero y
  · intro m qy
    obtain ⟨y, rfl⟩ := modQuotientMk_surjective (ZMod (r ^ (m + 1))) r qy
    obtain ⟨x, hx⟩ :=
      ZMod.castHom_surjective (n := r ^ (m + 2)) (m := r ^ (m + 1))
        (pow_dvd_pow r (Nat.le_succ (m + 1))) y
    refine ⟨modQuotientMk (ZMod (r ^ (m + 2))) r x, ?_⟩
    rw [modQuotientMap_mk]
    exact congrArg (modQuotientMk (ZMod (r ^ (m + 1))) r) hx
  · intro m x hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    change ZMod.castHom (pow_dvd_pow r (Nat.le_succ (m + 1))) (ZMod (r ^ (m + 1)))
      (z : ZMod (r ^ (m + 2))) = 0 at hx
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    rcases hx with ⟨t, ht⟩
    let w : ℤ := ((r ^ m : ℕ) : ℤ) * t
    refine ⟨(w : ZMod (r ^ (m + 2))), ?_⟩
    have hz : (r : ℤ) * w = z := by
      rw [ht, Nat.pow_succ', Nat.cast_mul, mul_assoc]
    rw [← natCast_zsmul, zsmul_eq_mul, ← Int.cast_mul, hz]

/-- Canonical additive homomorphism `ℤ_[p] ->+ TowerLimit (zmodPowTower p)` from `p`-adic integers
into the inverse limit of `ZMod (p^(m+1))`. -/
@[expose] noncomputable def padicIntToTowerLimit (p : ℕ) [Fact (Nat.Prime p)] :
    ℤ_[p] →+ TowerLimit (zmodPowTower p) where
  toFun z := ⟨fun m => PadicInt.toZModPow (m + 1) z, fun m => by
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1)))
      (PadicInt.toZModPow (m + 2) z) = PadicInt.toZModPow (m + 1) z
    rw [ZMod.castHom_apply]
    exact PadicInt.cast_toZModPow (m + 1) (m + 2) (Nat.le_succ (m + 1)) z⟩
  map_zero' := by
    apply Subtype.ext
    ext m
    exact map_zero (PadicInt.toZModPow (m + 1))
  map_add' x y := by
    apply Subtype.ext
    ext m
    exact map_add (PadicInt.toZModPow (m + 1)) x y

/-- Degree-`2` prime-to-`3` cyclotomic transfer pair on `ZMod 3` (`[ℚ(μ_3) : ℚ] = 2`). -/
@[expose] def zmodThreeTransfer :
    TransferHom (ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) where
  resK :=
    { toFun := fun x => (x, x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  corK :=
    { toFun := fun p => p.1 + p.2
      map_zero' := add_zero 0
      map_add' := fun p q => add_add_add_comm p.1 q.1 p.2 q.2 }
  resH :=
    { toFun := fun x => (x, x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  corH :=
    { toFun := fun p => p.1 + p.2
      map_zero' := add_zero 0
      map_add' := fun p q => add_add_add_comm p.1 q.1 p.2 q.2 }

/-- Stabilized `ZMod 3` tower for finite-source `3`-primary Chern descent. -/
@[expose] def zmodThreeConstTower : ModPowTower (fun _ : ℕ => ZMod 3) where
  proj _ := AddMonoidHom.id (ZMod 3)

/-- Finite-source Bott-twisted Chern tower `2 • id : ZMod 3 ->+ ZMod 3` (`i = 1`, `(2i)! = 2`). -/
@[expose] def zmodThreeChernHom : ChernTowerHom (ZMod 3) (fun _ : ℕ => ZMod 3) where
  hom _ := nsmulAddMonoidHom 2

/-- Ground verification of degree-`2` prime-to-`3` cyclotomic transfer, Adams intertwining, and
finite-source Chern inverse-limit surjectivity on `ZMod 3`. -/
theorem zmodThree_finite_ground :
    IsCyclotomicTransfer zmodThreeTransfer (nsmulAddMonoidHom 2) (nsmulAddMonoidHom 2) 2 ∧
      IsAdamsIntertwiner (nsmulAddMonoidHom 2) (zmodThreeChernHom.hom 0) 2 1 ∧
      (IsCoherentChernTower zmodThreeConstTower zmodThreeChernHom ∧
        ∀ x : TowerLimit zmodThreeConstTower,
          (2 * 1).factorial • x ∈
            (chernLimitHom zmodThreeConstTower zmodThreeChernHom (fun _ => rfl)).range) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨fun _ => rfl, ?_⟩⟩
  · ext x
    · rfl
    · rfl
  · ext p
    change 2 • p.1 + 2 • p.2 = 2 • (p.1 + p.2)
    exact (smul_add 2 p.1 p.2).symm
  · intro y
    change y + y = 2 • y
    exact (two_smul ℕ y).symm
  · intro x
    change 2 • (2 • x) = (2 ^ 1) • (2 • x)
    rw [pow_one]
  · intro x
    have hfac : ∀ m : ℕ, HasFactorialCokernel (zmodThreeChernHom.hom m) 1 := by
      intro m y
      exact ⟨y, rfl⟩
    exact uniform_factorial_limit zmodThreeConstTower zmodThreeChernHom (fun _ => rfl) hfac x

/-- `3`-adic Bott-twisted projective Chern tower `3 • id` on `ZMod (3^(m+1))` (`i = 2`,
`(2i)! = 24 = 3 * 8`). -/
@[expose] def zmodThreeProjChern :
    ProjectiveChernHom (fun m => ZMod (3 ^ (m + 1))) (fun m => ZMod (3 ^ (m + 1))) where
  hom _ := nsmulAddMonoidHom 3

/-- Coherence of `zmodThreeProjChern` on `zmodPowTower 3`. -/
theorem isCoherent_zmodThreeProj :
    IsCoherentProjChern (zmodPowTower 3) (zmodPowTower 3) zmodThreeProjChern := by
  intro m
  ext x
  change (zmodPowTower 3).proj m (3 • x) = 3 • (zmodPowTower 3).proj m x
  exact map_nsmul ((zmodPowTower 3).proj m) 3 x

/-- The mod-`3` layer of `zmodThreeProjChern` has `3`-torsion cokernel. -/
theorem zmodThree_hasCokernelAnn : HasCokernelAnnihilator (zmodThreeProjChern.hom 0) 3 := by
  intro y
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact (zmod_nsmul_eq_zero y).symm

/-- Prime-to-`3` scalar multiplication by `2` is bijective on `ZMod 3` via `coprimeNsmulEquiv`. -/
theorem zmodThree_coprime_bijective :
    Function.Bijective (coprimeNsmulEquiv (A := ZMod 3) (d := 2) (r := 3) (m := 1)
      zmod_nsmul_eq_zero (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm) :=
  (coprimeNsmulEquiv _ _).bijective

/-- Ground membership of the zero thread in `towerLimitSubgroup (zmodPowTower r)`. -/
theorem zero_mem_towerSubgroup (r : ℕ) :
    (0 : ∀ m : ℕ, ZMod (r ^ (m + 1))) ∈ towerLimitSubgroup (zmodPowTower r) :=
  (towerLimitSubgroup (zmodPowTower r)).zero_mem

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Ground `3`-adic descent over `ℤ_[3]` and `ZMod (3^(m+1))` (`i = 2`, `(2i)! = 24`):
`zmodPowTower 3` is a Nakayama mod-`3` tower, `2` acts invertibly on cokernels, and `24 • x` lifts
across the full infinite tower for every `3`-adic integer `z : ℤ_[3]`. -/
theorem padicThree_chern_descent (z : ℤ_[3]) :
    (2 * 2).factorial • padicIntToTowerLimit 3 z ∈
      (projChernLimitHom (zmodPowTower 3) (zmodPowTower 3) zmodThreeProjChern
        isCoherent_zmodThreeProj).range := by
  have hfac : ∀ m : ℕ, HasFactorialCokernel (zmodThreeProjChern.hom m) 2 := by
    intro m y
    refine ⟨8 • y, ?_⟩
    change 3 • (8 • y) = (2 * 2).factorial • y
    rw [← mul_smul]
    rfl
  exact proj_uniform_mem_limit (zmodPowTower 3) (zmodPowTower 3) zmodThreeProjChern
    isCoherent_zmodThreeProj hfac (padicIntToTowerLimit 3 z)

/-- `5`-adic Bott-twisted projective Chern tower `2 • id` on `ZMod (5^(m+1))` (`i = 2`,
`(2i)! = 24`, coprime to `5`). -/
@[expose] def zmodFiveProjChern :
    ProjectiveChernHom (fun m => ZMod (5 ^ (m + 1))) (fun m => ZMod (5 ^ (m + 1))) where
  hom _ := nsmulAddMonoidHom 2

/-- Coherence of `zmodFiveProjChern` on `zmodPowTower 5`. -/
theorem isCoherent_zmodFiveProj :
    IsCoherentProjChern (zmodPowTower 5) (zmodPowTower 5) zmodFiveProjChern := by
  intro m
  ext x
  change (zmodPowTower 5).proj m (2 • x) = 2 • (zmodPowTower 5).proj m x
  exact map_nsmul ((zmodPowTower 5).proj m) 2 x

/-- Degree-`4` prime-to-`5` cyclotomic action is bijective on `coker(zmodFiveProjChern.hom 0)`. -/
theorem zmodFive_coker_bijective :
    Function.Bijective (coprimeCokernelEquiv (zmodFiveProjChern.hom 0) (d := 4) (r := 5) (m := 1)
      zmod_nsmul_eq_zero (Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm) :=
  (coprimeCokernelEquiv _ _ _).bijective

/-- Ground `5`-adic Nakayama descent over `ℤ_[5]` and `ZMod (5^(m+1))` (`i = 2`, `(2i)! = 24`,
`gcd(24, 5) = 1`): `(2 * 2)!`-cokernel control at the mod-`5` base level `m = 0` lifts by Nakayama
to full surjectivity onto `TowerLimit (zmodPowTower 5)`, hitting every `z : ℤ_[5]`. -/
theorem padicFive_chern_descent (z : ℤ_[5]) :
    padicIntToTowerLimit 5 z ∈
      (projChernLimitHom (zmodPowTower 5) (zmodPowTower 5) zmodFiveProjChern
        isCoherent_zmodFiveProj).range := by
  have hnak5 : IsNakayamaModTower (zmodPowTower 5) 5 := isNakayama_zmodPowTower 5
  have hcop24 : Nat.Coprime (2 * 2).factorial 5 := by
    change Nat.Coprime 24 5
    exact (Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm
  have hc0 : HasFactorialCokernel (zmodFiveProjChern.hom 0) 2 := by
    intro y
    refine ⟨12 • y, ?_⟩
    change 2 • (12 • y) = (2 * 2).factorial • y
    rw [← mul_smul]
    rfl
  exact (proj_nakayama_mem_limit (zmodPowTower 5) (nakayama_proj_surj_ker hnak5).1 hnak5
    zmodFiveProjChern isCoherent_zmodFiveProj hcop24 hc0).1
      (padicIntToTowerLimit 5 z)

end PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.PadicChernDescent
