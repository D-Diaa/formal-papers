/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffineTits
public import PaperLib.AlgebraicGeometry.ParahoricFlag.AlcoveFacet
public import PaperLib.AlgebraicGeometry.ParahoricFlag.MoyPrasad

/-!
# Facet Conjugation and Moy–Prasad Realization of Parahoric Subgroups

This module establishes the ramified-conjugation characterization of the Moy–Prasad filtration
subgroup `moyPrasadAutSubgroup k (fun j => ∑ i, D.weight j i * x i)` attached to any rational
apartment point `x : Fin t.rank → ℚ`, and proves that every ambient parahoric subgroup `P_J`
maps into the corresponding Moy–Prasad subgroup while the affine simple reflection representatives
satisfy `affineSimpleRep k D a ∈ moyPrasadAutSubgroup ↔ a ∈ J`.

## Main definitions

* `laurentRamify` and `powerSeriesRamify`: `N`-fold ramification `t ↦ ϖ^N`.
* `facetDenom`, `facetCocharVec`, `facetWeightInt`, `facetRootInt`, `facetTorusShift`,
  `facetConjMap`: clearing denominators of `x : Fin t.rank → ℚ` to obtain the injective
  homomorphism `g ↦ δ * ρ_N(g) * δ⁻¹` on `D.points (LaurentSeries k)`.

## Main theorems

* `mem_range_powerSeriesPointsMap_iff`: integral matrix criterion for `D.points (PowerSeries k)`.
* `mem_moyPrasadAutSubgroup_iff_facetConjMap_mem_range`: exact characterization
  `g ∈ moyPrasadAutSubgroup k wt ↔ facetConjMap k D x g ∈ (powerSeriesPointsMap k D).range`.
* `chevalleyIwahori_le_moyPrasad_of_mem_closedAlcove`: `I₀ ≤ moyPrasadAutSubgroup` on the closed
  fundamental alcove.
* `affineSimpleRep_mem_moyPrasad_iff_of_mem_alcoveFacet`: exact wall criterion for affine simple
  reflections on a facet `x ∈ alcoveFacet (affineNodeEquiv '' J)`.
* `ambientParabolic_le_moyPrasad_of_mem_alcoveFacet`: `P_J ≤ moyPrasadAutSubgroup`.
-/

public section

open scoped TensorProduct Matrix
open TauCeti Multiplicative

namespace AlgebraicGeometry.Parahoric

universe u

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Ramified Embeddings and Integral Matrix Criterion -/

section Ramification

/-- The `N`-fold ramified Laurent series embedding `k((t)) →+* k((ϖ))` sending `t ↦ ϖ^N`. -/
noncomputable def laurentRamify (k : Type u) [CommRing k] (N : ℕ+) :
    LaurentSeries k →+* LaurentSeries k :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (N : ℤ))
    (fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr N.ne_zero) h)
    (fun _ _ => mul_le_mul_iff_right₀ (Nat.cast_pos.mpr N.pos))

/-- The `N`-fold ramification ring homomorphism `laurentRamify k N` is injective. -/
theorem laurentRamify_injective (k : Type u) [CommRing k] (N : ℕ+) :
    Function.Injective (laurentRamify k N) :=
  HahnSeries.embDomain_injective (f :=
    ⟨⟨AddMonoidHom.mulLeft (N : ℤ),
      fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr N.ne_zero) h⟩,
      fun {_ _} => mul_le_mul_iff_right₀ (Nat.cast_pos.mpr N.pos)⟩)

/-- `laurentRamify k N` sends a monomial `c t^n` to `c ϖ^(N * n)`. -/
theorem laurentRamify_single (k : Type u) [CommRing k] (N : ℕ+) (n : ℤ) (c : k) :
    laurentRamify k N (HahnSeries.single n c) =
      HahnSeries.single ((N : ℤ) * n) c :=
  HahnSeries.embDomain_single

/-- The `(N * n)`-th coefficient of `laurentRamify k N f` equals the `n`-th coefficient of `f`. -/
theorem laurentRamify_coeff_mul (k : Type u) [CommRing k] (N : ℕ+)
    (f : LaurentSeries k) (n : ℤ) :
    (laurentRamify k N f).coeff ((N : ℤ) * n) = f.coeff n :=
  HahnSeries.embDomain_coeff

/-- The `m`-th coefficient of `laurentRamify k N f` vanishes whenever `N` does not divide `m`. -/
theorem laurentRamify_coeff_of_not_dvd (k : Type u) [CommRing k] (N : ℕ+)
    (f : LaurentSeries k) {m : ℤ} (hm : ¬ ((N : ℤ) ∣ m)) :
    (laurentRamify k N f).coeff m = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  exact hm ⟨n, hn.symm⟩

/-- A Laurent series `f` lies in `HahnSeries.nonnegSubring ℤ k` if and only if
`laurentRamify k N f` does. -/
theorem laurentRamify_mem_nonnegSubring_iff (k : Type u) [CommRing k] (N : ℕ+)
    (f : LaurentSeries k) :
    laurentRamify k N f ∈ HahnSeries.nonnegSubring ℤ k ↔
      f ∈ HahnSeries.nonnegSubring ℤ k := by
  rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero,
    HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero]
  constructor
  · intro h n hn
    rw [← laurentRamify_coeff_mul k N f n]
    exact h ((N : ℤ) * n) (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr N.pos) hn)
  · intro h m hm
    by_cases hd : (N : ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := hd
      rw [laurentRamify_coeff_mul]
      have hn : n < 0 := by
        have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr N.pos
        nlinarith
      exact h n hn
    · exact laurentRamify_coeff_of_not_dvd k N f hd

/-- The `N`-fold ramified power-series embedding `k[[t]] →+* k[[ϖ]]` sending `t ↦ ϖ^N`. -/
noncomputable def powerSeriesRamify (k : Type u) [CommRing k] (N : ℕ+) :
    PowerSeries k →+* PowerSeries k :=
  (HahnSeries.toPowerSeries (R := k)).toRingHom.comp <|
    (HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (N : ℕ))
      (fun _ _ h => mul_left_cancel₀ N.ne_zero h)
      (fun _ _ => mul_le_mul_iff_right₀ N.pos)).comp
      (HahnSeries.toPowerSeries (R := k)).symm.toRingHom

/-- Compatibility of `powerSeriesRamify k N` and `laurentRamify k N` under
`HahnSeries.ofPowerSeries ℤ k`. -/
theorem ofPowerSeries_powerSeriesRamify (k : Type u) [CommRing k] (N : ℕ+)
    (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k (powerSeriesRamify k N f) =
      laurentRamify k N (HahnSeries.ofPowerSeries ℤ k f) := by
  ext m
  by_cases hm0 : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    rw [HahnSeries.ofPowerSeries_apply_coeff, powerSeriesRamify]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      HahnSeries.coeff_toPowerSeries]
    by_cases hd : (N : ℕ) ∣ n
    · obtain ⟨q, rfl⟩ := hd
      have h1 : (HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (N : ℕ))
            (fun _ _ h => mul_left_cancel₀ N.ne_zero h)
            (fun _ _ => mul_le_mul_iff_right₀ N.pos)
            (HahnSeries.toPowerSeries.symm f)).coeff ((N : ℕ) * q) = PowerSeries.coeff q f :=
        (HahnSeries.embDomain_coeff (f :=
          ⟨⟨AddMonoidHom.mulLeft (N : ℕ), fun _ _ h => mul_left_cancel₀ N.ne_zero h⟩,
            fun {_ _} => mul_le_mul_iff_right₀ N.pos⟩)
          (x := HahnSeries.toPowerSeries.symm f) (a := q)).trans (by simp)
      rw [h1, Nat.cast_mul, laurentRamify_coeff_mul, HahnSeries.ofPowerSeries_apply_coeff]
    · have h1 : (HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (N : ℕ))
            (fun _ _ h => mul_left_cancel₀ N.ne_zero h)
            (fun _ _ => mul_le_mul_iff_right₀ N.pos)
            (HahnSeries.toPowerSeries.symm f)).coeff n = 0 := by
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨q, hq⟩
        exact hd ⟨q, hq.symm⟩
      rw [h1]
      symm
      apply laurentRamify_coeff_of_not_dvd
      intro hdZ
      exact hd (Int.ofNat_dvd.mp hdZ)
  · have hlt : m < 0 := lt_of_not_ge hm0
    have hL : (HahnSeries.ofPowerSeries ℤ k (powerSeriesRamify k N f)).coeff m = 0 := by
      have hmem : HahnSeries.ofPowerSeries ℤ k (powerSeriesRamify k N f) ∈
          HahnSeries.nonnegSubring ℤ k := by
        rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero]
        intro g hg
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨n, hn⟩
        rw [Nat.castOrderEmbedding_apply] at hn
        omega
      exact (HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp hmem) m hlt
    have hR : (laurentRamify k N (HahnSeries.ofPowerSeries ℤ k f)).coeff m = 0 := by
      have hmem : HahnSeries.ofPowerSeries ℤ k f ∈ HahnSeries.nonnegSubring ℤ k := by
        rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero]
        intro g hg
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨n, hn⟩
        rw [Nat.castOrderEmbedding_apply] at hn
        omega
      exact (HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp
        ((laurentRamify_mem_nonnegSubring_iff k N _).mpr hmem)) m hlt
    rw [hL, hR]

/-- Over a field `k`, `HahnSeries.nonnegSubring ℤ k` coincides with the range of
`HahnSeries.ofPowerSeries ℤ k`. -/
theorem mem_nonnegSubring_iff_mem_ofPowerSeries_range (k : Type u) [Field k]
    (f : LaurentSeries k) :
    f ∈ HahnSeries.nonnegSubring ℤ k ↔ f ∈ (HahnSeries.ofPowerSeries ℤ k).range := by
  rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero, mem_ofPowerSeries_range_iff k]
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      by_contra hlt
      push Not at hlt
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hf) (h f.order hlt)
  · rintro (rfl | hord) n hn
    · simp
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hord)

private theorem mem_points_of_injective_map {D : t.ChevalleyDatum ht}
    {A B : Type u} [CommRing A] [CommRing B] {φ : A →+* B} (hφ : Function.Injective φ)
    {g₀ : Matrix.GeneralLinearGroup (Fin D.dim) A}
    (hg : Matrix.GeneralLinearGroup.map φ g₀ ∈ D.points B) :
    g₀ ∈ D.points A := by
  rw [D.mem_points_iff]
  intro x hx
  apply hφ
  rw [map_zero]
  have hnat := congrArg (fun p => p.ofConv x)
    (GeneralLinear.mapValue_pointsMulEquiv_symm_apply D.dim φ.toIntAlgHom g₀)
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hnat
  exact hnat.trans ((D.mem_points_iff B _).mp hg x hx)

/-- A `k((t))`-point of `D` comes from `D.points (PowerSeries k)` iff all matrix entries of `g`
and `g⁻¹` lie in `HahnSeries.nonnegSubring ℤ k`. -/
theorem mem_range_powerSeriesPointsMap_iff (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (g : D.points (LaurentSeries k)) :
    g ∈ (powerSeriesPointsMap k D).range ↔
      (∀ i j : Fin D.dim,
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j ∈
            HahnSeries.nonnegSubring ℤ k) ∧
      (∀ i j : Fin D.dim,
        ((↑(g⁻¹ : D.points (LaurentSeries k)) :
            Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j ∈
            HahnSeries.nonnegSubring ℤ k) := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [coe_powerSeriesPointsMap, Matrix.GeneralLinearGroup.map_apply]
      exact (mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mpr ⟨_, rfl⟩
    · rw [← map_inv, coe_powerSeriesPointsMap, Matrix.GeneralLinearGroup.map_apply]
      exact (mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mpr ⟨_, rfl⟩
  · rintro ⟨hg, hginv⟩
    have hg' : ∀ i j, ∃ a : PowerSeries k,
        HahnSeries.ofPowerSeries ℤ k a =
          ((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j :=
      fun i j => (mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mp (hg i j)
    have hginv' : ∀ i j, ∃ a : PowerSeries k,
        HahnSeries.ofPowerSeries ℤ k a =
          ((↑(g⁻¹ : D.points (LaurentSeries k)) :
              Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j :=
      fun i j => (mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mp (hginv i j)
    let M : Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k) := fun i j => (hg' i j).choose
    let M' : Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k) := fun i j => (hginv' i j).choose
    have hM : M.map (HahnSeries.ofPowerSeries ℤ k) =
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) :=
      Matrix.ext fun i j => (hg' i j).choose_spec
    have hM' : M'.map (HahnSeries.ofPowerSeries ℤ k) =
        ((↑(g⁻¹ : D.points (LaurentSeries k)) :
            Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) :=
      Matrix.ext fun i j => (hginv' i j).choose_spec
    have hMM' : M * M' = 1 := by
      refine Matrix.ext fun i j => ?_
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
      have h1 : ((M * M').map (HahnSeries.ofPowerSeries ℤ k)) i j =
          ((1 : Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)).map
            (HahnSeries.ofPowerSeries ℤ k)) i j := by
        rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
        have hmul : g.1.val * g.1.inv = 1 := g.1.val_inv
        exact congrArg (fun A : Matrix _ _ _ => A i j) hmul
      simpa using h1
    have hM'M : M' * M = 1 := by
      refine Matrix.ext fun i j => ?_
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
      have h1 : ((M' * M).map (HahnSeries.ofPowerSeries ℤ k)) i j =
          ((1 : Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)).map
            (HahnSeries.ofPowerSeries ℤ k)) i j := by
        rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
        have hmul : g.1.inv * g.1.val = 1 := g.1.inv_val
        exact congrArg (fun A : Matrix _ _ _ => A i j) hmul
      simpa using h1
    let g₀ : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k) := ⟨M, M', hMM', hM'M⟩
    have hg₀_map : Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) g₀ = g.1 := by
      apply Units.ext
      exact hM
    have hg₀_mem : g₀ ∈ D.points (PowerSeries k) :=
      mem_points_of_injective_map (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k))
        (hg₀_map ▸ g.2)
    refine ⟨⟨g₀, hg₀_mem⟩, Subtype.ext ?_⟩
    rw [coe_powerSeriesPointsMap]
    exact hg₀_map

/-- Functorial action of `laurentRamify k N` on `D.points (LaurentSeries k)`. -/
noncomputable def laurentRamifyPoints (k : Type u) [Field k] (D : t.ChevalleyDatum ht) (N : ℕ+) :
    D.points (LaurentSeries k) →* D.points (LaurentSeries k) :=
  (D.pointsPresentation (LaurentSeries k)).map
    (D.pointsPresentation (LaurentSeries k)) (laurentRamify k N)

/-- Coercing `laurentRamifyPoints k D N g` to `GL_{D.dim}(k((t)))` applies `laurentRamify k N`
entrywise to `g`. -/
theorem coe_laurentRamifyPoints (k : Type u) [Field k] (D : t.ChevalleyDatum ht) (N : ℕ+)
    (g : D.points (LaurentSeries k)) :
    (laurentRamifyPoints k D N g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) =
      Matrix.GeneralLinearGroup.map (laurentRamify k N)
        (g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) := by
  rw [laurentRamifyPoints]
  exact GeneralLinear.IntegralPointsPresentation.coe_map
    (D.pointsPresentation (LaurentSeries k))
    (D.pointsPresentation (LaurentSeries k))
    (laurentRamify k N) g

/-- The induced `N`-fold ramification homomorphism `laurentRamifyPoints k D N` is injective. -/
theorem laurentRamifyPoints_injective (k : Type u) [Field k] (D : t.ChevalleyDatum ht) (N : ℕ+) :
    Function.Injective (laurentRamifyPoints k D N) := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.map_injective (f := laurentRamify k N)
    (laurentRamify_injective k N)
  rw [← coe_laurentRamifyPoints, ← coe_laurentRamifyPoints, h]

/-- `laurentRamifyPoints k D N` acts on root subgroup elements by applying `laurentRamify k N`
to the root parameter. -/
theorem laurentRamifyPoints_rootSubgroupPoints (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (N : ℕ+) (γ : Fin t.numRoots) (a : LaurentSeries k) :
    laurentRamifyPoints k D N (D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a)) =
      D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (laurentRamify k N a)) := by
  simpa [laurentRamifyPoints] using
    D.map_rootSubgroupPoints (laurentRamify k N) γ (ofAdd a)

/-- `laurentRamifyPoints k D N` acts on diagonal torus points by applying `laurentRamify k N`
to each unit coordinate. -/
theorem laurentRamifyPoints_torusPoints (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (N : ℕ+) (s : Fin t.rank → (LaurentSeries k)ˣ) :
    laurentRamifyPoints k D N (D.torusPoints (LaurentSeries k) s) =
      D.torusPoints (LaurentSeries k)
        (fun r => Units.map (laurentRamify k N : LaurentSeries k →* LaurentSeries k) (s r)) := by
  apply Subtype.ext
  rw [coe_laurentRamifyPoints]
  exact map_torusPoints_eq D (laurentRamify k N) s

/-- `laurentRamifyPoints k D N` preserves the integral subgroup
`(powerSeriesPointsMap k D).range`. -/
theorem laurentRamifyPoints_mem_range_powerSeriesPointsMap (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (N : ℕ+) {g : D.points (LaurentSeries k)}
    (hg : g ∈ (powerSeriesPointsMap k D).range) :
    laurentRamifyPoints k D N g ∈ (powerSeriesPointsMap k D).range := by
  rw [mem_range_powerSeriesPointsMap_iff] at hg ⊢
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [coe_laurentRamifyPoints, Matrix.GeneralLinearGroup.map_apply,
      laurentRamify_mem_nonnegSubring_iff]
    exact hg.1 i j
  · rw [← map_inv, coe_laurentRamifyPoints, Matrix.GeneralLinearGroup.map_apply,
      laurentRamify_mem_nonnegSubring_iff]
    exact hg.2 i j

end Ramification

/-! ### 2. Exact Entry Criterion for `moyPrasadAutSubgroup` and Facet Conjugation -/

section FacetConjugation

/-- Exact matrix-entry characterization of `moyPrasadAutSubgroup k wt`: an invertible matrix `g`
preserves all Moy–Prasad lattices iff every nonzero coefficient `(g i j).coeff n` and
`(g⁻¹ i j).coeff n` satisfies `wt j - wt i ≤ n`. -/
theorem mem_moyPrasadAutSubgroup_iff_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : Type u) [Field k] (wt : ι → ℚ) (g : Matrix.GeneralLinearGroup ι (LaurentSeries k)) :
    g ∈ moyPrasadAutSubgroup k wt ↔
      (∀ (i j : ι) (n : ℤ), ((g : Matrix ι ι (LaurentSeries k)) i j).coeff n ≠ 0 →
        wt j - wt i ≤ (n : ℚ)) ∧
      (∀ (i j : ι) (n : ℤ),
        (((g⁻¹ : Matrix.GeneralLinearGroup ι (LaurentSeries k)) :
          Matrix ι ι (LaurentSeries k)) i j).coeff n ≠ 0 →
        wt j - wt i ≤ (n : ℚ)) := by
  have hhalf : ∀ M : Matrix ι ι (LaurentSeries k),
      (∀ (r : ℚ) (v : ι → LaurentSeries k),
        v ∈ moyPrasadLattice k wt r → M.mulVec v ∈ moyPrasadLattice k wt r) ↔
      (∀ (i j : ι) (n : ℤ), (M i j).coeff n ≠ 0 → wt j - wt i ≤ (n : ℚ)) := by
    intro M
    constructor
    · intro h i j n hne
      have hv : Pi.single j (HahnSeries.single (moyPrasadExp wt (wt j) j) (1 : k)) ∈
          moyPrasadLattice k wt (wt j) :=
        single_basis_mem_moyPrasadLattice wt (wt j) j
      have hmv := (mem_moyPrasadLattice_iff_coeff_eq_zero.mp (h (wt j) _ hv)) i
      have hexpj : moyPrasadExp wt (wt j) j = 0 := by simp [moyPrasadExp_def]
      have hmul : M.mulVec (Pi.single j (HahnSeries.single (0 : ℤ) (1 : k))) i = M i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, HahnSeries.single_zero_one]
      rw [hexpj, hmul] at hmv
      have hge : moyPrasadExp wt (wt j) i ≤ n := by
        by_contra hlt
        exact hne (hmv n (lt_of_not_ge hlt))
      exact (Int.le_ceil (wt j - wt i)).trans (by exact_mod_cast hge)
    · intro h r v hv
      rw [mem_moyPrasadLattice_iff_coeff_eq_zero] at hv ⊢
      intro i m hm
      simp only [Matrix.mulVec, dotProduct]
      rw [HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : (M i j).coeff p.1 = 0
      · rw [h1, zero_mul]
      · have hle := h i j p.1 h1
        have hlt2 : p.2 < moyPrasadExp wt r j := by
          have hm' : (m : ℚ) < r - wt i := by
            have : m < Int.ceil (r - wt i) := hm
            exact (Int.lt_ceil).mp this
          have hp2 : (p.2 : ℚ) < r - wt j := by
            have hadd : (p.1 : ℚ) + (p.2 : ℚ) = (m : ℚ) := by exact_mod_cast hp.2.2
            linarith
          exact Int.lt_ceil.mpr hp2
        rw [hv j p.2 hlt2, mul_zero]
  rw [mem_moyPrasadAutSubgroup_iff, hhalf, hhalf]

/-- Positive common denominator clearing all rational coordinates of `x : Fin t.rank → ℚ`. -/
def facetDenom (x : Fin t.rank → ℚ) : ℕ+ :=
  ⟨∏ i : Fin t.rank, (x i).den, Finset.prod_pos fun i _ => (x i).pos⟩

/-- Integer vector `m` satisfying `(facetDenom x : ℚ) * x i = (m i : ℚ)`. -/
def facetScaledInt (x : Fin t.rank → ℚ) (i : Fin t.rank) : ℤ :=
  (x i).num * ((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℤ)

/-- Multiplying `x i` by the common denominator `facetDenom x` yields the integer
`facetScaledInt x i`. -/
theorem facetDenom_mul_eq_facetScaledInt (x : Fin t.rank → ℚ) (i : Fin t.rank) :
    ((facetDenom x : ℕ) : ℚ) * x i = (facetScaledInt x i : ℚ) := by
  have hprod : (facetDenom x : ℕ) = (x i).den * ∏ j ∈ Finset.univ.erase i, (x j).den :=
    (Finset.mul_prod_erase Finset.univ (fun j => (x j).den) (Finset.mem_univ i)).symm
  rw [hprod, facetScaledInt, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc,
    mul_comm ((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℚ), ← mul_assoc, Rat.den_mul_eq_num]

/-- Integer cocharacter vector in the basis dual to `D.weightLatticeBasis` representing
`(facetDenom x : ℚ) • x`. -/
noncomputable def facetCocharVec (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (r : Fin t.rank) : ℤ :=
  ∑ j : Fin t.rank, (D.weightLatticeBasis r : Fin t.rank → ℤ) j * facetScaledInt x j

/-- The rational cocharacter attached to `facetCocharVec D x` equals
`((facetDenom x : ℕ) : ℚ) • x`. -/
theorem cocharRat_facetCocharVec (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) :
    cocharRat D (facetCocharVec D x) = ((facetDenom x : ℕ) : ℚ) • x := by
  let Bq : Matrix (Fin t.rank) (Fin t.rank) ℚ := (weightBasisMatrix D).map (Int.castRingHom ℚ)
  have hdet : IsUnit Bq.det := by
    rw [isUnit_iff_ne_zero]
    have hm : Bq.det = (Int.castRingHom ℚ) (weightBasisMatrix D).det :=
      (RingHom.map_det (Int.castRingHom ℚ) (weightBasisMatrix D)).symm
    rw [hm]
    exact Int.cast_ne_zero.mpr (weightBasisMatrix_det_ne_zero D)
  have hmul : Bq *ᵥ cocharRat D (facetCocharVec D x) = Bq *ᵥ (((facetDenom x : ℕ) : ℚ) • x) := by
    ext r
    simp only [Bq, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast,
      weightBasisMatrix_apply, Pi.smul_apply, smul_eq_mul]
    rw [weightBasisMatrix_mulVec_cocharRat]
    simp only [facetCocharVec, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [facetDenom_mul_eq_facetScaledInt]
  calc cocharRat D (facetCocharVec D x)
      = Bq⁻¹ *ᵥ (Bq *ᵥ cocharRat D (facetCocharVec D x)) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = Bq⁻¹ *ᵥ (Bq *ᵥ (((facetDenom x : ℕ) : ℚ) • x)) := by rw [hmul]
    _ = ((facetDenom x : ℕ) : ℚ) • x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Scaled integer weight `N * ⟨D.weight j, x⟩ ∈ ℤ`. -/
noncomputable def facetWeightInt (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (j : Fin D.dim) : ℤ :=
  ∑ r : Fin t.rank, D.coordinateWeight j r * facetCocharVec D x r

/-- Scaling the weight evaluation `⟨D.weight j, x⟩` by `facetDenom x` gives the integer
`facetWeightInt D x j`. -/
theorem facetDenom_mul_weightEval (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (j : Fin D.dim) :
    ((facetDenom x : ℕ) : ℚ) * (∑ i : Fin t.rank, (D.weight j i : ℚ) * x i) =
      (facetWeightInt D x j : ℚ) := by
  have h := cocharRat_apply_weight D (facetCocharVec D x) ⟨D.weight j, D.weight_mem_weightLattice j⟩
  rw [cocharRat_facetCocharVec] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.mul_sum]
  calc ∑ i : Fin t.rank, ((facetDenom x : ℕ) : ℚ) * ((D.weight j i : ℚ) * x i)
      = ∑ i : Fin t.rank, (D.weight j i : ℚ) * (((facetDenom x : ℕ) : ℚ) * x i) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ r : Fin t.rank,
          ((D.weightLatticeBasis.repr ⟨D.weight j, D.weight_mem_weightLattice j⟩ r : ℤ) : ℚ) *
            (facetCocharVec D x r : ℚ) := h
    _ = (facetWeightInt D x j : ℚ) := by
        simp only [facetWeightInt, Int.cast_sum, Int.cast_mul, D.coordinateWeight_def]

/-- Scaled integer root evaluation `N * ⟨γ, x⟩ ∈ ℤ`. -/
noncomputable def facetRootInt (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (γ : Fin t.numRoots) : ℤ :=
  ∑ r : Fin t.rank, D.coordinateRoot γ r * facetCocharVec D x r

/-- Scaling the root evaluation `⟨γ, x⟩` by `facetDenom x` gives the integer
`facetRootInt D x γ`. -/
theorem facetDenom_mul_root' (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (γ : Fin t.numRoots) :
    ((facetDenom x : ℕ) : ℚ) * (t.rationalRootSystem ht).root' γ x =
      (facetRootInt D x γ : ℚ) := by
  have h := root'_cocharRat D γ (facetCocharVec D x)
  rw [cocharRat_facetCocharVec, map_smul, smul_eq_mul] at h
  exact h

/-- Torus element `δ = diag(ϖ^{w_j})` in `D.points (LaurentSeries k)` associated to `x`. -/
noncomputable def facetTorusShift (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : D.points (LaurentSeries k) :=
  D.torusPoints (LaurentSeries k) (fun r => laurentUniformizer k ^ facetCocharVec D x r)

private theorem torusCharacter_laurentUniformizer_zpow (k : Type u) [Field k]
    (v c : Fin t.rank → ℤ) :
    ((TauCeti.torusCharacter (fun r => laurentUniformizer k ^ v r) c :
        (LaurentSeries k)ˣ) : LaurentSeries k) =
      HahnSeries.single (∑ r : Fin t.rank, c r * v r) (1 : k) := by
  rw [TauCeti.torusCharacter_def]
  simp only [← zpow_mul, mul_comm (v _), Finset.prod_zpow_eq_zpow_sum]
  exact laurentUniformizer_zpow k _

/-- The `(i, j)`-matrix entry of `facetTorusShift k D x` is `ϖ^(facetWeightInt D x i)` on the
diagonal and `0` off the diagonal. -/
theorem coe_facetTorusShift_apply (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (i j : Fin D.dim) :
    ((facetTorusShift k D x : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j =
      if i = j then HahnSeries.single (facetWeightInt D x i) (1 : k) else 0 := by
  rw [facetTorusShift, D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    TauCeti.diagGL_coe, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    exact torusCharacter_laurentUniformizer_zpow k (facetCocharVec D x) (D.coordinateWeight i)
  · rfl

/-- The `(i, j)`-matrix entry of `(facetTorusShift k D x)⁻¹` is `ϖ^(-facetWeightInt D x i)` on
the diagonal and `0` off the diagonal. -/
theorem coe_facetTorusShift_inv_apply (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (i j : Fin D.dim) :
    ((↑(facetTorusShift k D x)⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j =
      if i = j then HahnSeries.single (-facetWeightInt D x i) (1 : k) else 0 := by
  have hinv : (facetTorusShift k D x)⁻¹ =
      D.torusPoints (LaurentSeries k)
        (fun r => laurentUniformizer k ^ (-facetCocharVec D x r)) := by
    rw [facetTorusShift, ← map_inv]
    congr 1; ext r; simp
  rw [hinv, D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
    TauCeti.diagGL_coe, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    have hsum : ∑ r : Fin t.rank, D.coordinateWeight i r * (-facetCocharVec D x r) =
        -facetWeightInt D x i := by
      simp [facetWeightInt, Finset.sum_neg_distrib]
    rw [← hsum]
    exact torusCharacter_laurentUniformizer_zpow k (fun r => -facetCocharVec D x r)
      (D.coordinateWeight i)
  · rfl

/-- The injective conjugation-by-`δ` ramification homomorphism
`g ↦ δ * ρ_N(g) * δ⁻¹` on `D.points (LaurentSeries k)`. -/
noncomputable def facetConjMap (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : D.points (LaurentSeries k) →* D.points (LaurentSeries k) :=
  (MulAut.conj (facetTorusShift k D x)).toMonoidHom.comp
    (laurentRamifyPoints k D (facetDenom x))

/-- Evaluation formula for `facetConjMap k D x` as conjugation of `laurentRamifyPoints` by
`facetTorusShift k D x`. -/
@[simp]
theorem facetConjMap_apply (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (g : D.points (LaurentSeries k)) :
    facetConjMap k D x g =
      facetTorusShift k D x * laurentRamifyPoints k D (facetDenom x) g *
        (facetTorusShift k D x)⁻¹ := by
  rfl

/-- The ramified-conjugation homomorphism `facetConjMap k D x` is injective. -/
theorem facetConjMap_injective (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Function.Injective (facetConjMap k D x) :=
  (MulAut.conj (facetTorusShift k D x)).injective.comp
    (laurentRamifyPoints_injective k D (facetDenom x))

/-- `facetConjMap k D x` sends the root element `u_γ(a)` to
`u_γ(ϖ^(facetRootInt D x γ) * laurentRamify k (facetDenom x) a)`. -/
theorem facetConjMap_rootSubgroupPoints (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (γ : Fin t.numRoots) (a : LaurentSeries k) :
    facetConjMap k D x (D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a)) =
      D.rootSubgroupPoints γ (LaurentSeries k)
        (ofAdd (HahnSeries.single (facetRootInt D x γ) (1 : k) *
          laurentRamify k (facetDenom x) a)) := by
  rw [facetConjMap_apply, laurentRamifyPoints_rootSubgroupPoints, facetTorusShift,
    D.torusPoints_conj_rootSubgroupPoints]
  congr 2
  rw [torusCharacter_laurentUniformizer_zpow]
  rfl

/-- `facetConjMap k D x` sends the monomial root element `u_γ(c t^m)` to
`u_γ(c ϖ^(facetRootInt D x γ + facetDenom x * m))`. -/
theorem facetConjMap_rootSubgroupPoints_single (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (γ : Fin t.numRoots) (m : ℤ) (c : k) :
    facetConjMap k D x
        (D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.single m c))) =
      D.rootSubgroupPoints γ (LaurentSeries k)
        (ofAdd (HahnSeries.single (facetRootInt D x γ + (facetDenom x : ℤ) * m) c)) := by
  rw [facetConjMap_rootSubgroupPoints, laurentRamify_single, HahnSeries.single_mul_single, one_mul]

/-- The `(i, j)`-matrix entry of `facetConjMap k D x g` shifts the ramified `(i, j)`-entry of `g`
by `ϖ^(facetWeightInt D x i - facetWeightInt D x j)`. -/
theorem coe_facetConjMap_apply (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (g : D.points (LaurentSeries k)) (i j : Fin D.dim) :
    ((facetConjMap k D x g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j =
      HahnSeries.single (facetWeightInt D x i - facetWeightInt D x j) (1 : k) *
        laurentRamify k (facetDenom x)
          (((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j) := by
  rw [facetConjMap_apply]
  have hmul : (((facetTorusShift k D x * laurentRamifyPoints k D (facetDenom x) g *
      (facetTorusShift k D x)⁻¹ : D.points (LaurentSeries k)) :
        Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j =
      ∑ p : Fin D.dim, ∑ q : Fin D.dim,
        ((facetTorusShift k D x : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i p *
        ((laurentRamifyPoints k D (facetDenom x) g :
            Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) p q *
        ((↑(facetTorusShift k D x)⁻¹ :
            Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) q j := by
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hmul]
  simp only [coe_facetTorusShift_apply, coe_facetTorusShift_inv_apply, coe_laurentRamifyPoints,
    Matrix.GeneralLinearGroup.map_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq']
  rw [mul_right_comm, HahnSeries.single_mul_single, one_mul, sub_eq_add_neg]

/-- **Exact Moy–Prasad characterization via facet conjugation**: a point `g ∈ D.points k((t))`
lies in `moyPrasadAutSubgroup k (fun j => ∑ i, D.weight j i * x i)` if and only if its
ramified-and-conjugated image `facetConjMap k D x g` lies in `(powerSeriesPointsMap k D).range`. -/
theorem mem_moyPrasadAutSubgroup_iff_facetConjMap_mem_range (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) (g : D.points (LaurentSeries k)) :
    (g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) ∈
        moyPrasadAutSubgroup k (fun j => ∑ i : Fin t.rank, (D.weight j i : ℚ) * x i) ↔
      facetConjMap k D x g ∈ (powerSeriesPointsMap k D).range := by
  let wt : Fin D.dim → ℚ := fun j => ∑ i : Fin t.rank, (D.weight j i : ℚ) * x i
  have hentry : ∀ h : D.points (LaurentSeries k),
      (∀ (i j : Fin D.dim) (n : ℤ),
        (((h : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j).coeff n ≠ 0 →
          wt j - wt i ≤ (n : ℚ)) ↔
      ∀ i j : Fin D.dim,
        ((facetConjMap k D x h : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i j ∈
          HahnSeries.nonnegSubring ℤ k := by
    intro h
    have hNpos : (0 : ℚ) < ((facetDenom x : ℕ) : ℚ) := by exact_mod_cast (facetDenom x).pos
    constructor
    · intro hh i j
      rw [coe_facetConjMap_apply, HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero]
      intro m hm
      rw [HahnSeries.coeff_single_mul, one_mul]
      set d := m - (facetWeightInt D x i - facetWeightInt D x j)
      by_cases hd : ((facetDenom x : ℕ) : ℤ) ∣ d
      · obtain ⟨n, hn⟩ := hd
        rw [hn, laurentRamify_coeff_mul]
        by_contra hne
        have hle := hh i j n hne
        have hscaled : (facetWeightInt D x j : ℚ) - (facetWeightInt D x i : ℚ) ≤
            ((facetDenom x : ℕ) : ℚ) * (n : ℚ) := by
          rw [← facetDenom_mul_weightEval D x j, ← facetDenom_mul_weightEval D x i, ← mul_sub]
          exact mul_le_mul_of_nonneg_left hle hNpos.le
        have hscaledZ : facetWeightInt D x j - facetWeightInt D x i ≤
            ((facetDenom x : ℕ) : ℤ) * n := by exact_mod_cast hscaled
        omega
      · exact laurentRamify_coeff_of_not_dvd k (facetDenom x) _ hd
    · intro hh i j n hne
      have hnonneg := HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp (hh i j)
      rw [coe_facetConjMap_apply] at hnonneg
      have hgeZ : 0 ≤ ((facetDenom x : ℕ) : ℤ) * n +
          (facetWeightInt D x i - facetWeightInt D x j) := by
        by_contra hlt
        push Not at hlt
        have hc := hnonneg (((facetDenom x : ℕ) : ℤ) * n +
          (facetWeightInt D x i - facetWeightInt D x j)) hlt
        rw [HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right,
          laurentRamify_coeff_mul] at hc
        exact hne hc
      have hgeQ : (facetWeightInt D x j : ℚ) - (facetWeightInt D x i : ℚ) ≤
          ((facetDenom x : ℕ) : ℚ) * (n : ℚ) := by
        have : facetWeightInt D x j - facetWeightInt D x i ≤ ((facetDenom x : ℕ) : ℤ) * n := by
          omega
        exact_mod_cast this
      rw [← facetDenom_mul_weightEval D x j, ← facetDenom_mul_weightEval D x i, ← mul_sub] at hgeQ
      exact le_of_mul_le_mul_left hgeQ hNpos
  rw [mem_moyPrasadAutSubgroup_iff_coeff, mem_range_powerSeriesPointsMap_iff]
  have hinv_coe :
      (((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k))⁻¹ :
          Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) =
      ((↑(g⁻¹ : D.points (LaurentSeries k)) :
          Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) := rfl
  have hinv_map : (facetConjMap k D x g)⁻¹ = facetConjMap k D x g⁻¹ := (map_inv _ _).symm
  rw [hinv_coe, hinv_map]
  exact and_congr (hentry g) (hentry g⁻¹)

end FacetConjugation

/-! ### 3. Moy–Prasad Realization of Parahoric Subgroups -/

section ParahoricRealization

/-- Every proper subset `J ≠ Set.univ` of affine Dynkin nodes admits a rational apartment point
`x ∈ alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht) (affineNodeEquiv t ht '' J)`. -/
theorem exists_facetPoint_of_ne_univ (J : Set (Option (Fin t.rank))) (hJ : J ≠ Set.univ) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    ∃ x : Fin t.rank → ℚ,
      x ∈ RootPairing.alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)
        (affineNodeEquiv t ht '' J) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rw [← Set.Nonempty, RootPairing.alcoveFacet_nonempty_iff]
  intro huniv
  apply hJ
  ext a
  simp only [Set.mem_univ, iff_true]
  have ha : affineNodeEquiv t ht a ∈ affineNodeEquiv t ht '' J := by rw [huniv]; trivial
  obtain ⟨b, hb, hab⟩ := ha
  rwa [← (affineNodeEquiv t ht).injective hab]

/-- Explicit coordinate sum formula for the rational root evaluation
`(t.rationalRootSystem ht).root' γ x`. -/
theorem root'_rationalRootSystem_eq_sum (γ : Fin t.numRoots) (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).root' γ x =
      ∑ i : Fin t.rank, ((t.simplyConnectedRootDatum ht).root γ i : ℚ) * x i := by
  rw [RootPairing.root', DynkinType.toLinearMap_rationalRootSystem, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DynkinType.root_rationalRootSystem]

/-- Every positive root `γ` satisfies `0 ≤ ⟨γ, x⟩ ≤ 1` at any point `x` in the closed
fundamental alcove. -/
theorem root'_mem_closedFundamentalAlcove_pos
    {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.closedFundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht))
    {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 ≤ (t.rationalRootSystem ht).root' γ x ∧ (t.rationalRootSystem ht).root' γ x ≤ 1 := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  have h1 : ∀ i ∈ (t.rationalBase ht).support, 0 ≤ (t.rationalRootSystem ht).root' i x :=
    (RootPairing.mem_closedFundamentalAlcove _ _).mp hx |>.1
  have h2 : (t.rationalRootSystem ht).root' (t.rationalBase ht).highestRoot x ≤ 1 :=
    (RootPairing.mem_closedFundamentalAlcove _ _).mp hx |>.2
  refine ⟨?_, (RootPairing.root'_le_root'_highestRoot h1 γ).trans h2⟩
  obtain ⟨f, -, hf⟩ :=
    exists_root_eq_sum_nat_of_mem_posRoots (t.rationalRootSystem ht) (t.rationalBase ht) hγ
  simp only [RootPairing.root', hf, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_nonneg fun i hi => nsmul_nonneg (h1 i hi) (f i)

/-- Every negative root `γ` satisfies `-1 ≤ ⟨γ, x⟩ ≤ 0` at any point `x` in the closed
fundamental alcove. -/
theorem root'_mem_closedFundamentalAlcove_neg
    {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.closedFundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht))
    {γ : Fin t.numRoots}
    (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    -1 ≤ (t.rationalRootSystem ht).root' γ x ∧ (t.rationalRootSystem ht).root' γ x ≤ 0 := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let mγ := (t.rationalRootSystem ht).reflectionPerm γ γ
  have hmγ : mγ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    rw [mem_posRoots]
    exact (TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots _ _ _).mpr hγ
  have hpos := root'_mem_closedFundamentalAlcove_pos hx hmγ
  have hneg : (t.rationalRootSystem ht).root' mγ x = -(t.rationalRootSystem ht).root' γ x := by
    rw [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply]
  rw [hneg] at hpos
  exact ⟨by linarith, by linarith⟩

/-- For any `x` in the closed fundamental alcove, `chevalleyIwahori k D` maps into
`moyPrasadAutSubgroup k wt`. -/
theorem chevalleyIwahori_le_moyPrasad_of_mem_closedAlcove (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.closedFundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht)) :
    (chevalleyIwahori k D).map (D.points (LaurentSeries k)).subtype ≤
      moyPrasadAutSubgroup k (fun j => ∑ i : Fin t.rank, (D.weight j i : ℚ) * x i) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rintro _ ⟨g, hg, rfl⟩
  change (g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) ∈ _
  rw [mem_moyPrasadAutSubgroup_iff_facetConjMap_mem_range]
  obtain ⟨uNeg, huNeg, t₀, ht₀, uPos, huPos, rfl⟩ :=
    (mem_chevalleyIwahori_iff_exists_neg_torus_pos k D g).mp hg
  clear hg
  rw [map_mul, map_mul]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
  · rw [strictNegIwahori_def] at huNeg
    induction huNeg using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨γ, a, hγ, ha0, rfl⟩ := hy
      rw [facetConjMap_rootSubgroupPoints]
      have hroot : -1 ≤ (t.rationalRootSystem ht).root' γ x :=
        (root'_mem_closedFundamentalAlcove_neg hx hγ).1
      have hrootZ : -((facetDenom x : ℕ) : ℤ) ≤ facetRootInt D x γ := by
        have hq : -((facetDenom x : ℕ) : ℚ) ≤ (facetRootInt D x γ : ℚ) := by
          rw [← facetDenom_mul_root' D x γ]
          have hN : (0 : ℚ) < ((facetDenom x : ℕ) : ℚ) := by exact_mod_cast (facetDenom x).pos
          nlinarith
        exact_mod_cast hq
      have hmem_nn : HahnSeries.single (facetRootInt D x γ) (1 : k) *
          laurentRamify k (facetDenom x) (HahnSeries.ofPowerSeries ℤ k a) ∈
          HahnSeries.nonnegSubring ℤ k := by
        rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero]
        intro m hm
        rw [HahnSeries.coeff_single_mul, one_mul]
        by_cases hd : ((facetDenom x : ℕ) : ℤ) ∣ (m - facetRootInt D x γ)
        · obtain ⟨n, hn⟩ := hd
          rw [hn, laurentRamify_coeff_mul]
          by_cases hn0 : n ≤ 0
          · rcases lt_or_eq_of_le hn0 with hneg | rfl
            · have hnn : HahnSeries.ofPowerSeries ℤ k a ∈ HahnSeries.nonnegSubring ℤ k :=
                (mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mpr ⟨a, rfl⟩
              exact (HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp hnn) n hneg
            · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
                PowerSeries.coeff_zero_eq_constantCoeff]
              exact ha0
          · have hge1 : 1 ≤ n := by omega
            have hNpos : (0 : ℤ) < ((facetDenom x : ℕ) : ℤ) := Nat.cast_pos.mpr (facetDenom x).pos
            have : ((facetDenom x : ℕ) : ℤ) ≤ ((facetDenom x : ℕ) : ℤ) * n :=
              le_mul_of_one_le_right hNpos.le hge1
            omega
        · exact laurentRamify_coeff_of_not_dvd k (facetDenom x) _ hd
      obtain ⟨b, hb⟩ := (mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mp hmem_nn
      exact ⟨D.rootSubgroupPoints γ (PowerSeries k) (ofAdd b), by
        rw [powerSeriesPointsMap_rootSubgroupPoints, hb]⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha => rw [map_inv]; exact Subgroup.inv_mem _ iha
  · obtain ⟨s, rfl⟩ := (mem_integralTorus_iff k D t₀).mp ht₀
    rw [facetConjMap_apply, powerSeriesPointsMap_torusPoints, laurentRamifyPoints_torusPoints]
    have hcomm : facetTorusShift k D x *
        D.torusPoints (LaurentSeries k)
          (fun r => Units.map (laurentRamify k (facetDenom x) : LaurentSeries k →* LaurentSeries k)
            (Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) (s r))) *
        (facetTorusShift k D x)⁻¹ =
        D.torusPoints (LaurentSeries k)
          (fun r => Units.map (laurentRamify k (facetDenom x) : LaurentSeries k →* LaurentSeries k)
            (Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k)
              (s r))) := by
      rw [facetTorusShift, ← map_mul, ← map_inv, ← map_mul]
      refine congrArg (D.torusPoints (LaurentSeries k)) (funext fun r => ?_)
      simp [mul_comm, mul_left_comm]
    rw [hcomm, ← laurentRamifyPoints_torusPoints, ← powerSeriesPointsMap_torusPoints]
    exact laurentRamifyPoints_mem_range_powerSeriesPointsMap k D (facetDenom x)
      ⟨D.torusPoints (PowerSeries k) s, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_integralPosPoints_iff k D uPos).mp huPos
    clear huPos
    rw [D.positivePoints_eq_closure] at hu
    induction hu using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨γ, hγ, a, rfl⟩ := hy
      rw [← ofAdd_toAdd a, powerSeriesPointsMap_rootSubgroupPoints, facetConjMap_rootSubgroupPoints]
      have hroot : 0 ≤ (t.rationalRootSystem ht).root' γ x :=
        (root'_mem_closedFundamentalAlcove_pos hx hγ).1
      have hrootZ : 0 ≤ facetRootInt D x γ := by
        have hq : (0 : ℚ) ≤ (facetRootInt D x γ : ℚ) := by
          rw [← facetDenom_mul_root' D x γ]
          exact mul_nonneg (by exact_mod_cast (facetDenom x).pos.le) hroot
        exact_mod_cast hq
      have hmem_nn : HahnSeries.single (facetRootInt D x γ) (1 : k) *
          laurentRamify k (facetDenom x) (HahnSeries.ofPowerSeries ℤ k (toAdd a)) ∈
          HahnSeries.nonnegSubring ℤ k :=
        Subring.mul_mem _ (HahnSeries.single_mem_nonnegSubring hrootZ 1)
          ((laurentRamify_mem_nonnegSubring_iff k (facetDenom x) _).mpr
            ((mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mpr ⟨toAdd a, rfl⟩))
      obtain ⟨b, hb⟩ := (mem_nonnegSubring_iff_mem_ofPowerSeries_range k _).mp hmem_nn
      exact ⟨D.rootSubgroupPoints γ (PowerSeries k) (ofAdd b), by
        rw [powerSeriesPointsMap_rootSubgroupPoints, hb]⟩
    | one => rw [map_one, map_one]; exact Subgroup.one_mem _
    | mul a b _ _ iha ihb => rw [map_mul, map_mul]; exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha => rw [map_inv, map_inv]; exact Subgroup.inv_mem _ iha

private theorem weylElement_mul_simpleCorootPoints_eq_root_prod (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (i : Fin t.rank) (s : (LaurentSeries k)ˣ) :
    D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
        D.simpleCorootPoints i (LaurentSeries k) s =
      D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
        (D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
          D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k)
            (ofAdd (-(s : LaurentSeries k))) *
          (D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1)⁻¹) *
        D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
        D.simpleCorootPoints i (LaurentSeries k) (-1) := by
  let α := t.simpleIndex ht i
  let n := D.weylElement α (LaurentSeries k) 1
  have hex := D.weylElement_mul_rootSubgroup_mul_weylElement i (LaurentSeries k) (-s)
  simp only [Units.val_neg, inv_neg, neg_neg] at hex
  have h1 : D.simpleCorootPoints i (LaurentSeries k) s⁻¹ * n =
      D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
        (n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n) *
        D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) := by
    have hinv_x : (D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))⁻¹ =
        D.rootSubgroupPoints α (LaurentSeries k)
          (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) := by
      rw [ofAdd_neg, map_inv]
    calc D.simpleCorootPoints i (LaurentSeries k) s⁻¹ * n
        = (D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))⁻¹ *
            (D.rootSubgroupPoints α (LaurentSeries k)
                (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)) *
              D.simpleCorootPoints i (LaurentSeries k) s⁻¹ * n *
              D.rootSubgroupPoints α (LaurentSeries k)
                (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            (D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd ((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))⁻¹ := by group
      _ = D.rootSubgroupPoints α (LaurentSeries k)
            (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            (n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n) *
            D.rootSubgroupPoints α (LaurentSeries k)
              (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) := by
          rw [hinv_x, ← hex]
  have hn_sq : n * n = D.simpleCorootPoints i (LaurentSeries k) (-1) :=
    D.weylElement_mul_self i (LaurentSeries k)
  have hcomm : D.simpleCorootPoints i (LaurentSeries k) (-1) *
      D.rootSubgroupPoints α (LaurentSeries k)
        (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) =
      D.rootSubgroupPoints α (LaurentSeries k)
        (ofAdd (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
      D.simpleCorootPoints i (LaurentSeries k) (-1) := by
    have hc := D.simpleCorootPoints_conj_rootSubgroup i (LaurentSeries k) (-1)
      (-((s⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))
    simp only [Units.val_neg, Units.val_one, neg_sq, one_pow, one_mul] at hc
    exact mul_inv_eq_iff_eq_mul.mp hc
  have hswap : n * D.simpleCorootPoints i (LaurentSeries k) s =
      D.simpleCorootPoints i (LaurentSeries k) s⁻¹ * n :=
    D.weylElement_mul_simpleCorootPoints i (LaurentSeries k) s
  rw [hswap, h1]
  have hn_mid : n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n =
      (n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n⁻¹) *
        D.simpleCorootPoints i (LaurentSeries k) (-1) := by
    calc n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n
        = (n * D.rootSubgroupPoints α (LaurentSeries k) (ofAdd (-(s : LaurentSeries k))) * n⁻¹) *
            (n * n) := by group
      _ = _ := by rw [hn_sq]
  rw [hn_mid, mul_assoc, mul_assoc, hcomm]
  dsimp only [α, n]
  group

private theorem rootSubgroupPoints_mem_range_powerSeriesPointsMap_iff (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots) (a : LaurentSeries k) :
    D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) ∈ (powerSeriesPointsMap k D).range ↔
      a ∈ (HahnSeries.ofPowerSeries ℤ k).range := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  constructor
  · rintro ⟨h, hh⟩
    have hent : ∀ r s : Fin D.dim,
        ((([γ].map fun δ => D.rootSubgroupPoints δ (LaurentSeries k) (ofAdd a)).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) r s ∈
        (HahnSeries.ofPowerSeries ℤ k).range := by
      intro r s
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← hh,
        coe_powerSeriesPointsMap]
      exact ⟨((h : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) :
        Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)) r s, rfl⟩
    by_cases hγ : (t.rationalBase ht).IsPos γ
    · exact extract_posRoot_coords_mem_subring D (HahnSeries.ofPowerSeries ℤ k).range
        (chevalleyIntDeg t ht) (fun δ hδ => chevalleyIntDeg_pos_of_posRoot t ht hδ)
        (List.nodup_singleton γ)
        (fun _ hmem => by rw [List.mem_singleton.mp hmem]; exact (mem_posRoots _ _ _).mpr hγ)
        (List.pairwise_singleton _ γ) (fun _ => a) hent γ (List.mem_singleton_self γ)
    · exact extract_negRoot_coords_mem_subring D (HahnSeries.ofPowerSeries ℤ k).range
        (chevalleyIntDeg t ht) (fun δ hδ => chevalleyIntDeg_neg_of_negRoot t ht hδ)
        (List.nodup_singleton γ)
        (fun _ hmem => by rw [List.mem_singleton.mp hmem]; exact (mem_negRoots _ _ _).mpr hγ)
        (List.pairwise_singleton _ γ) (fun _ => a) hent γ (List.mem_singleton_self γ)
  · rintro ⟨b, rfl⟩
    exact ⟨D.rootSubgroupPoints γ (PowerSeries k) (ofAdd b),
      powerSeriesPointsMap_rootSubgroupPoints k D γ b⟩

private theorem simpleCorootPoints_neg_one_mem_integralTorus (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (i : Fin t.rank) :
    D.simpleCorootPoints i (LaurentSeries k) (-1) ∈ integralTorus k D := by
  rw [D.simpleCorootPoints_eq_torusPoints, mem_integralTorus_iff]
  refine ⟨D.simpleCorootParameter i (PowerSeries k) (-1), ?_⟩
  rw [powerSeriesPointsMap_torusPoints]
  refine congrArg (D.torusPoints (LaurentSeries k)) (funext fun r => ?_)
  rw [D.simpleCorootParameter_apply, D.simpleCorootParameter_apply, map_zpow]
  congr 1
  apply Units.ext
  simp

/-- For `x ∈ alcoveFacet (affineNodeEquiv '' J)`, the affine simple reflection representative
`affineSimpleRep k D a` lies in `moyPrasadAutSubgroup k wt` if and only if `a ∈ J`. -/
theorem affineSimpleRep_mem_moyPrasad_iff_of_mem_alcoveFacet (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {J : Set (Option (Fin t.rank))} {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)
        (affineNodeEquiv t ht '' J))
    (a : Option (Fin t.rank)) :
    ((affineSimpleRep k D a : D.points (LaurentSeries k)) :
        Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) ∈
        moyPrasadAutSubgroup k (fun j => ∑ i : Fin t.rank, (D.weight j i : ℚ) * x i) ↔
      a ∈ J := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rw [mem_moyPrasadAutSubgroup_iff_facetConjMap_mem_range]
  have hxA : x ∈
      RootPairing.closedFundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht) :=
    RootPairing.alcoveFacet_subset_closedFundamentalAlcove _ _ _ hx
  have hfacet := (RootPairing.mem_alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)).mp hx
  have hT_le_I : integralTorus k D ≤ chevalleyIwahori k D := by
    rw [← chevalleyIwahori_inf_weylSubgroup k D]
    exact inf_le_left
  constructor
  · intro hr
    by_contra haJ
    have hpos : 0 < (t.rationalBase ht).affineSimpleRoot (affineNodeEquiv t ht a) x :=
      hfacet.2 (affineNodeEquiv t ht a) (fun ⟨b, hb, hab⟩ =>
        haJ ((affineNodeEquiv t ht).injective hab ▸ hb))
    let γ : Fin t.numRoots := match a with
      | none => (t.simplyConnectedRootDatum ht).reflectionPerm (t.rationalBase ht).highestRoot
          (t.rationalBase ht).highestRoot
      | some i => t.simpleIndex ht i
    let m : ℤ := match a with | none => 1 | some _ => 0
    have hval : (t.rationalRootSystem ht).root' γ x + (m : ℚ) =
        (t.rationalBase ht).affineSimpleRoot (affineNodeEquiv t ht a) x := by
      cases a with
      | none =>
        dsimp only [γ, m]
        rw [affineNodeEquiv_none, RootPairing.Base.affineSimpleRoot_none,
          ← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self,
          LinearMap.neg_apply, Int.cast_one]
        ring
      | some i =>
        dsimp only [γ, m]
        rw [affineNodeEquiv_some, RootPairing.Base.affineSimpleRoot_some, Int.cast_zero, add_zero]
    have hgen_mem : facetConjMap k D x
        (D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.single m (1 : k)))) ∈
        (powerSeriesPointsMap k D).range := by
      rw [facetConjMap_rootSubgroupPoints_single,
        rootSubgroupPoints_mem_range_powerSeriesPointsMap_iff,
        ← mem_nonnegSubring_iff_mem_ofPowerSeries_range]
      apply HahnSeries.single_mem_nonnegSubring
      have hq : (0 : ℚ) ≤ (facetRootInt D x γ + (facetDenom x : ℤ) * m : ℚ) := by
        rw [← facetDenom_mul_root' D x γ]
        have hN : (0 : ℚ) < ((facetDenom x : ℕ) : ℚ) := by exact_mod_cast (facetDenom x).pos
        have : ((facetDenom x : ℕ) : ℚ) * (t.rationalRootSystem ht).root' γ x +
            ((facetDenom x : ℤ) : ℚ) * (m : ℚ) =
            ((facetDenom x : ℕ) : ℚ) * ((t.rationalRootSystem ht).root' γ x + (m : ℚ)) := by
          push_cast; ring
        rw [this, hval]
        exact mul_nonneg hN.le hpos.le
      exact_mod_cast hq
    have hconj_mem : facetConjMap k D x
        ((affineSimpleRep k D a : D.points (LaurentSeries k)) *
          D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.single m (1 : k))) *
          (affineSimpleRep k D a : D.points (LaurentSeries k))⁻¹) ∈
        (powerSeriesPointsMap k D).range := by
      rw [map_mul, map_mul, map_inv]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hr hgen_mem) (Subgroup.inv_mem _ hr)
    obtain ⟨γ', u, hconj, hord⟩ :=
      weylSubgroup_conj_rootSubgroupPoints_order k D (affineSimpleRep k D a) γ
    rw [hconj, facetConjMap_rootSubgroupPoints,
      rootSubgroupPoints_mem_range_powerSeriesPointsMap_iff,
      ← mem_nonnegSubring_iff_mem_ofPowerSeries_range] at hconj_mem
    have hu_ne : (u : LaurentSeries k) * HahnSeries.single m (1 : k) ≠ 0 :=
      mul_ne_zero (Units.ne_zero u) (HahnSeries.single_ne_zero one_ne_zero)
    have hord_prod : ((u : LaurentSeries k) * HahnSeries.single m (1 : k)).order =
        (u : LaurentSeries k).order + m := by
      rw [HahnSeries.order_mul (Units.ne_zero u) (HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_single one_ne_zero]
    have hord_neg : (t.rationalRootSystem ht).root' γ' x + ((u : LaurentSeries k).order : ℚ) +
        (m : ℚ) < 0 := by
      have hs := hord ((affineWeylProj k D (affineSimpleRep k D a))⁻¹ x)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply, ← AffineEquiv.inv_def,
        affineWeylProj_affineSimpleRep, RootPairing.Base.inv_affineWallReflection] at hs
      rw [hs]
      cases a with
      | none =>
        dsimp only [γ, m]
        rw [affineNodeEquiv_none, RootPairing.Base.affineWallReflection_none,
          ← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self,
          LinearMap.neg_apply, RootPairing.root'_affineCoreflection_self, Int.cast_one]
        rw [affineNodeEquiv_none, RootPairing.Base.affineSimpleRoot_none] at hpos
        linarith
      | some i =>
        dsimp only [γ, m]
        rw [affineNodeEquiv_some, RootPairing.Base.affineWallReflection_some,
          LinearEquiv.coe_toAffineEquiv, RootPairing.root'_coreflection,
          RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_zero, add_zero]
        rw [affineNodeEquiv_some, RootPairing.Base.affineSimpleRoot_some] at hpos
        linarith
    have hneg_idx : facetRootInt D x γ' +
        ((facetDenom x : ℕ) : ℤ) * ((u : LaurentSeries k).order + m) < 0 := by
      have hq : (facetRootInt D x γ' : ℚ) +
          ((facetDenom x : ℕ) : ℚ) * (((u : LaurentSeries k).order : ℚ) + (m : ℚ)) < 0 := by
        rw [← facetDenom_mul_root' D x γ', ← mul_add]
        have hN : (0 : ℚ) < ((facetDenom x : ℕ) : ℚ) := by exact_mod_cast (facetDenom x).pos
        have : (t.rationalRootSystem ht).root' γ' x +
            (((u : LaurentSeries k).order : ℚ) + (m : ℚ)) < 0 := by linarith
        exact mul_neg_of_pos_of_neg hN this
      exact_mod_cast hq
    have hcoeff0 := (HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp hconj_mem)
      (facetRootInt D x γ' + ((facetDenom x : ℕ) : ℤ) * ((u : LaurentSeries k).order + m))
      hneg_idx
    rw [HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_left, laurentRamify_coeff_mul,
      ← hord_prod] at hcoeff0
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hu_ne) hcoeff0
  · intro haJ
    have hzero : (t.rationalBase ht).affineSimpleRoot (affineNodeEquiv t ht a) x = 0 :=
      hfacet.1 (affineNodeEquiv t ht a) ⟨a, haJ, rfl⟩
    cases a with
    | some i =>
      rw [affineNodeEquiv_some, RootPairing.Base.affineSimpleRoot_some] at hzero
      have hroot0 : facetRootInt D x (t.simpleIndex ht i) = 0 := by
        have hq : (facetRootInt D x (t.simpleIndex ht i) : ℚ) = 0 := by
          rw [← facetDenom_mul_root' D x (t.simpleIndex ht i), hzero, mul_zero]
        exact_mod_cast hq
      have hneg_root0 : facetRootInt D x
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
            (t.simpleIndex ht i)) = 0 := by
        have hq : (facetRootInt D x ((t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)) : ℚ) = 0 := by
          rw [← facetDenom_mul_root', ← DynkinType.reflectionPerm_rationalRootSystem,
            RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply, hzero, neg_zero, mul_zero]
        exact_mod_cast hq
      have hrep : (affineSimpleRep k D (some i) : D.points (LaurentSeries k)) =
          D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
            D.simpleCorootPoints i (LaurentSeries k) 1 := by
        rw [affineSimpleRep_some, map_one, mul_one]
      rw [hrep, weylElement_mul_simpleCorootPoints_eq_root_prod k D i 1,
        D.weylElement_conj_rootSubgroupPoints i (t.simpleIndex ht i) (LaurentSeries k)]
      simp only [Units.val_one, inv_one, map_mul]
      have hx1 : facetConjMap k D x
          (D.rootSubgroupPoints (t.simpleIndex ht i) (LaurentSeries k) (ofAdd (-1))) ∈
          (powerSeriesPointsMap k D).range := by
        rw [show (-1 : LaurentSeries k) = HahnSeries.single 0 (-1 : k) by
            simp [HahnSeries.single_zero_one],
          facetConjMap_rootSubgroupPoints_single, hroot0, mul_zero, add_zero,
          rootSubgroupPoints_mem_range_powerSeriesPointsMap_iff,
          ← mem_nonnegSubring_iff_mem_ofPowerSeries_range]
        exact HahnSeries.single_mem_nonnegSubring le_rfl (-1)
      have hy1 : facetConjMap k D x
          (D.rootSubgroupPoints
            ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
              (t.simpleIndex ht i)) (LaurentSeries k)
            (ofAdd (((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) :
              LaurentSeries k) * -1))) ∈ (powerSeriesPointsMap k D).range := by
        have hval : ((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) :
              LaurentSeries k) * -1 =
            HahnSeries.single 0
              (-((t.chevalleyWeylSign ht (t.simpleIndex ht i) (t.simpleIndex ht i) : ℤ) : k)) := by
          rw [mul_neg, mul_one, ← Int.cast_neg,
            ← map_intCast (HahnSeries.C (Γ := ℤ) (R := k)), HahnSeries.C_apply, Int.cast_neg]
        rw [hval, facetConjMap_rootSubgroupPoints_single, hneg_root0, mul_zero, add_zero,
          rootSubgroupPoints_mem_range_powerSeriesPointsMap_iff,
          ← mem_nonnegSubring_iff_mem_ofPowerSeries_range]
        exact HahnSeries.single_mem_nonnegSubring le_rfl _
      have hh1 : facetConjMap k D x (D.simpleCorootPoints i (LaurentSeries k) (-1)) ∈
          (powerSeriesPointsMap k D).range := by
        have hI : D.simpleCorootPoints i (LaurentSeries k) (-1) ∈ chevalleyIwahori k D :=
          hT_le_I (simpleCorootPoints_neg_one_mem_integralTorus k D i)
        exact (mem_moyPrasadAutSubgroup_iff_facetConjMap_mem_range k D x _).mp
          (chevalleyIwahori_le_moyPrasad_of_mem_closedAlcove k D hxA
            (Subgroup.mem_map_of_mem _ hI))
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx1 hy1) hx1) hh1
    | none =>
      rw [affineNodeEquiv_none, RootPairing.Base.affineSimpleRoot_none, sub_eq_zero] at hzero
      set θ := (t.rationalBase ht).highestRoot
      set mθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
      set l₀ := highestRootWeylWord t ht
      set i₀ := highestRootSimpleIndex t ht
      set α₀ := t.simpleIndex ht i₀
      set mα₀ := (t.simplyConnectedRootDatum ht).reflectionPerm α₀ α₀
      set m₀ := weylWordElem D (LaurentSeries k) l₀
      have hθ_spec := highestRootWeylWord_spec t ht
      have hm₀_mα₀ : (t.simplyConnectedRootDatum ht).weylGroupToPerm
          (t.geckWeylWordProd ht l₀) mα₀ = mθ := by
        apply (t.rationalRootSystem ht).root.injective
        have hlin : ∀ (l' : List (Fin t.rank)) (β : Fin t.numRoots),
            (t.rationalRootSystem ht).root
              ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l')
                ((t.simplyConnectedRootDatum ht).reflectionPerm β β)) =
            -(t.rationalRootSystem ht).root
              ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l') β) := by
          intro l'
          induction l' with
          | nil =>
            intro β
            rw [DynkinType.geckWeylWordProd_nil, map_one, Equiv.Perm.one_apply,
              Equiv.Perm.one_apply, ← DynkinType.reflectionPerm_rationalRootSystem,
              RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          | cons j tl ih =>
            intro β
            rw [DynkinType.geckWeylWordProd_cons, map_mul, Equiv.Perm.mul_apply,
              Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
              RootPairing.weylGroupToPerm_ofIdx_apply,
              ← congrFun (DynkinType.reflectionPerm_rationalRootSystem t ht) (t.simpleIndex ht j),
              RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm, ih, map_neg]
        rw [hlin l₀ α₀, hθ_spec]
        dsimp only [mθ]
        rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
      obtain ⟨ε₁, hε₁⟩ := weylWordElem_conj_rootSubgroupPoints D (LaurentSeries k) l₀ α₀
      obtain ⟨ε₂, hε₂⟩ := weylWordElem_conj_rootSubgroupPoints D (LaurentSeries k) l₀ mα₀
      rw [hθ_spec] at hε₁
      rw [hm₀_mα₀] at hε₂
      have hrootθ : facetRootInt D x θ = (facetDenom x : ℕ) := by
        have hq : (facetRootInt D x θ : ℚ) = ((facetDenom x : ℕ) : ℚ) := by
          rw [← facetDenom_mul_root' D x θ, ← hzero, mul_one]
        exact_mod_cast hq
      have hrootmθ : facetRootInt D x mθ = -((facetDenom x : ℕ) : ℤ) := by
        have hq : (facetRootInt D x mθ : ℚ) = -((facetDenom x : ℕ) : ℚ) := by
          rw [← facetDenom_mul_root' D x mθ]
          dsimp only [mθ]
          rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self,
            LinearMap.neg_apply, ← hzero]
          ring
        exact_mod_cast hq
      have hdecomp : (affineSimpleRep k D none : D.points (LaurentSeries k)) =
          (m₀ * D.rootSubgroupPoints α₀ (LaurentSeries k)
              (ofAdd (-(((laurentUniformizer k)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            m₀⁻¹) *
          (m₀ * (D.weylElement α₀ (LaurentSeries k) 1 *
              D.rootSubgroupPoints α₀ (LaurentSeries k)
                (ofAdd (-(laurentUniformizer k : LaurentSeries k))) *
              (D.weylElement α₀ (LaurentSeries k) 1)⁻¹) * m₀⁻¹) *
          (m₀ * D.rootSubgroupPoints α₀ (LaurentSeries k)
              (ofAdd (-(((laurentUniformizer k)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k))) *
            m₀⁻¹) *
          (m₀ * D.simpleCorootPoints i₀ (LaurentSeries k) (-1) * m₀⁻¹) := by
        rw [affineSimpleRep_none, weylElement_mul_simpleCorootPoints_eq_root_prod k D i₀
          (laurentUniformizer k)]
        dsimp only [m₀, α₀, i₀, l₀]
        group
      rw [hdecomp, hε₁, D.weylElement_conj_rootSubgroupPoints i₀ α₀ (LaurentSeries k), hε₂,
        map_mul, map_mul, map_mul]
      have hxθ : facetConjMap k D x
          (D.rootSubgroupPoints θ (LaurentSeries k)
            (ofAdd (((ε₁ : ℤ) : LaurentSeries k) *
              -(((laurentUniformizer k)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)))) ∈
          (powerSeriesPointsMap k D).range := by
        have hv : ((ε₁ : ℤ) : LaurentSeries k) *
              -(((laurentUniformizer k)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) =
            HahnSeries.single (-1 : ℤ) (-((ε₁ : ℤ) : k)) := by
          have hinv : (((laurentUniformizer k)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) =
              HahnSeries.single (-1 : ℤ) (1 : k) := by
            simpa using laurentUniformizer_zpow k (-1)
          rw [hinv, ← map_intCast (HahnSeries.C (Γ := ℤ) (R := k)), HahnSeries.C_apply,
            ← HahnSeries.single_neg, HahnSeries.single_mul_single]
          simp
        rw [hv, facetConjMap_rootSubgroupPoints_single, hrootθ,
          show ((facetDenom x : ℕ) : ℤ) + (facetDenom x : ℤ) * -1 = 0 by omega,
          rootSubgroupPoints_mem_range_powerSeriesPointsMap_iff,
          ← mem_nonnegSubring_iff_mem_ofPowerSeries_range]
        exact HahnSeries.single_mem_nonnegSubring le_rfl _
      have hxmθ : facetConjMap k D x
          (D.rootSubgroupPoints mθ (LaurentSeries k)
            (ofAdd (((ε₂ : ℤ) : LaurentSeries k) *
              (((t.chevalleyWeylSign ht α₀ α₀ : ℤ) : LaurentSeries k) *
                -(laurentUniformizer k : LaurentSeries k))))) ∈
          (powerSeriesPointsMap k D).range := by
        have hv : ((ε₂ : ℤ) : LaurentSeries k) *
              (((t.chevalleyWeylSign ht α₀ α₀ : ℤ) : LaurentSeries k) *
                -(laurentUniformizer k : LaurentSeries k)) =
            HahnSeries.single (1 : ℤ)
              (-(((ε₂ : ℤ) * (t.chevalleyWeylSign ht α₀ α₀ : ℤ) : ℤ) : k)) := by
          have h1 : (laurentUniformizer k : LaurentSeries k) = HahnSeries.single (1 : ℤ) (1 : k) :=
            by simpa using laurentUniformizer_zpow k 1
          rw [h1, ← mul_assoc, ← Int.cast_mul,
            ← map_intCast (HahnSeries.C (Γ := ℤ) (R := k)), HahnSeries.C_apply,
            ← HahnSeries.single_neg, HahnSeries.single_mul_single]
          simp
        rw [hv, facetConjMap_rootSubgroupPoints_single, hrootmθ,
          show -((facetDenom x : ℕ) : ℤ) + (facetDenom x : ℤ) * 1 = 0 by omega,
          rootSubgroupPoints_mem_range_powerSeriesPointsMap_iff,
          ← mem_nonnegSubring_iff_mem_ofPowerSeries_range]
        exact HahnSeries.single_mem_nonnegSubring le_rfl _
      have hh0 : facetConjMap k D x (m₀ * D.simpleCorootPoints i₀ (LaurentSeries k) (-1) * m₀⁻¹) ∈
          (powerSeriesPointsMap k D).range := by
        have hm0W : m₀ ∈ D.weylSubgroup (LaurentSeries k) :=
          weylWordElem_mem_weylSubgroup D (LaurentSeries k) l₀
        have htT : D.simpleCorootPoints i₀ (LaurentSeries k) (-1) ∈ integralTorus k D :=
          simpleCorootPoints_neg_one_mem_integralTorus k D i₀
        have htW : D.simpleCorootPoints i₀ (LaurentSeries k) (-1) ∈
            D.weylSubgroup (LaurentSeries k) :=
          (chevalleyIwahori_inf_weylSubgroup k D ▸ htT).2
        have hconjT : m₀ * D.simpleCorootPoints i₀ (LaurentSeries k) (-1) * m₀⁻¹ ∈
            integralTorus k D := by
          have hker := (affineWeylProj k D).normal_ker.conj_mem _
            ((mem_ker_affineWeylProj_iff k D ⟨_, htW⟩).mpr htT) ⟨m₀, hm0W⟩
          exact (mem_ker_affineWeylProj_iff k D _).mp hker
        exact (mem_moyPrasadAutSubgroup_iff_facetConjMap_mem_range k D x _).mp
          (chevalleyIwahori_le_moyPrasad_of_mem_closedAlcove k D hxA
            (Subgroup.mem_map_of_mem _ (hT_le_I hconjT)))
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hxθ hxmθ) hxθ) hh0

/-- Every ambient parahoric subgroup `P_J` maps into `moyPrasadAutSubgroup k wt` for any facet
point `x ∈ alcoveFacet (affineNodeEquiv '' J)`. -/
theorem ambientParabolic_le_moyPrasad_of_mem_alcoveFacet (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) {J : Set (Option (Fin t.rank))} {x : Fin t.rank → ℚ}
    (hx :
      let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x ∈ RootPairing.alcoveFacet (t.rationalRootSystem ht) (t.rationalBase ht)
        (affineNodeEquiv t ht '' J)) :
    ((chevalleyAffineTitsSystem k D).ambientParabolic
        ((chevalleyAffineTitsSimpleEquiv k D) ⁻¹' J)).map
        (D.points (LaurentSeries k)).subtype ≤
      moyPrasadAutSubgroup k (fun j => ∑ i : Fin t.rank, (D.weight j i : ℚ) * x i) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rw [ambientParabolic_eq_iwahori_sup_closure_simpleRep, Subgroup.map_sup]
  refine sup_le
    (chevalleyIwahori_le_moyPrasad_of_mem_closedAlcove k D
      (RootPairing.alcoveFacet_subset_closedFundamentalAlcove _ _ _ hx)) ?_
  rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro _ ⟨a, ha, rfl⟩
  exact (affineSimpleRep_mem_moyPrasad_iff_of_mem_alcoveFacet k D hx a).mpr ha

end ParahoricRealization

end AlgebraicGeometry.Parahoric
