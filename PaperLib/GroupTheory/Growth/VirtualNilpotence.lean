module

public import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree
public import PaperLib.GroupTheory.Growth.Exponential
public import PaperLib.GroupTheory.Growth.Nilpotent

import PaperLib.GroupTheory.Growth.QuasiIsometry
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Virtual Nilpotence, Virtually Free Growth Dichotomy, and Quasi-Isometric Rigidity

Wolf's polynomial word-growth theorem for finitely generated virtually nilpotent groups, the
complete word-growth dichotomy for finitely generated virtually free groups (ruling out
intermediate word growth and polynomial degrees `d ≥ 2`), quasi-isometric rank rigidity of free
abelian groups `Fin d → Multiplicative ℤ`, large-scale non-quasi-isometry between the integer
Heisenberg group `TauCeti.HeisenbergGroup ℤ` and free abelian groups `Fin d → Multiplicative ℤ` for
`d ≠ 4` (in particular at equal Hirsch length `d = 3`), and five-way structural and growth
separation across `Multiplicative (ZMod 2)`, `DihedralGroup 0`, `TauCeti.HeisenbergGroup ℤ`,
`StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`, and
`FreeGroup (Fin 2)`.

## Main declarations

* `Group.instHasPolynomialGrowthOfFGOfIsVirtuallyNilpotent`,
  `Group.HasPolynomialGrowth.of_fg_isVirtuallyNilpotent`,
  `Group.HasSubexponentialGrowth.of_fg_isVirtuallyNilpotent`,
  `Group.hasFoelnerSets_of_fg_isVirtuallyNilpotent`,
  `Group.amenable_of_fg_isVirtuallyNilpotent`: Wolf's polynomial and subexponential word-growth
  theorem for finitely generated virtually nilpotent groups, with counting-measure Følner and
  topological amenability corollaries via `Group.HasSubexponentialGrowth.hasFoelnerSets`.
* `Group.virtuallyFree_growth_trichotomy`, `Group.virtuallyFree_growth_disjoint`,
  `Group.not_hasIntermediateGrowth_of_isVirtuallyFree`,
  `Group.not_growthEquiv_pow_of_isVirtuallyFree`: exact three-regime growth classification
  (`1`, `n`, `2 ^ n`) and intermediate/higher-polynomial exclusions for virtually free groups.
* `Group.instFactClosureFreeAbelianStdGenFinset`,
  `TauCeti.HeisenbergGroup.instFactClosureStdGenFinset`,
  `Group.isQuasiIsometric_withWordDist_freeAbelian_iff`,
  `Group.not_isQuasiIsometric_heisenberg_freeAbelian`,
  `Group.not_isQuasiIsometric_heisenberg_freeAbelian_three`: `Fact` instances for `WithWordDist`,
  quasi-isometric rank rigidity of `ℤ^d`, and non-quasi-isometry between `H_3(ℤ)` and `ℤ^d`
  (`d ≠ 4`, and `d = 3`).
* `Group.growthRegime_multiplicative_zmod_two`, `Group.growthRegime_dihedralGroup_zero`,
  `Group.growthRegime_heisenbergGroup_int`, `Group.growthRegime_lamplighter`,
  `Group.growthRegime_freeGroup_two`: five-way algebraic and word-growth separation across the
  five canonical finitely generated model groups.
-/

public section

namespace Group

/-! ### 1. Wolf's Theorem for Finitely Generated Virtually Nilpotent Groups -/

section WolfVirtuallyNilpotent

/-- **Wolf's Theorem for Finitely Generated Virtually Nilpotent Groups**: every finitely generated
virtually nilpotent group `G` (`Group.IsVirtuallyNilpotent G`) has polynomial word growth. -/
theorem HasPolynomialGrowth.of_fg_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : HasPolynomialGrowth G := by
  obtain ⟨N, hNil, hFI⟩ := h
  have : Group.FG N := (fg_iff_fg_of_finiteIndex N).mp ‹Group.FG G›
  exact (hasPolynomialGrowth_iff_of_finiteIndex N).mp HasPolynomialGrowth.of_fg_isNilpotent

/-- `Fact`-mediated typeclass instance of Wolf's theorem (`Group.IsVirtuallyNilpotent` in `Mathlib`
is a `def` rather than a `class`, so `[Fact (Group.IsVirtuallyNilpotent G)]` enables automatic
`HasPolynomialGrowth G` synthesis). -/
instance (priority := 100) instHasPolynomialGrowthOfFGOfIsVirtuallyNilpotent {G : Type*} [Group G]
    [Group.FG G] [h : Fact (Group.IsVirtuallyNilpotent G)] : HasPolynomialGrowth G :=
  HasPolynomialGrowth.of_fg_isVirtuallyNilpotent h.out

/-- Every finitely generated virtually nilpotent group `G` (`Group.IsVirtuallyNilpotent G`) has
subexponential word growth. -/
theorem HasSubexponentialGrowth.of_fg_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : HasSubexponentialGrowth G := by
  have : HasPolynomialGrowth G := HasPolynomialGrowth.of_fg_isVirtuallyNilpotent h
  infer_instance

/-- Every finitely generated virtually nilpotent group admits counting-measure Følner sets via
Wolf's polynomial growth theorem and the Adel'son-Vel'skii–Shreider theorem
(`Group.HasSubexponentialGrowth.hasFoelnerSets`). -/
theorem hasFoelnerSets_of_fg_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : TauCeti.HasFoelnerSets G := by
  have : HasSubexponentialGrowth G := HasSubexponentialGrowth.of_fg_isVirtuallyNilpotent h
  exact HasSubexponentialGrowth.hasFoelnerSets

/-- Every finitely generated virtually nilpotent group is amenable (`TauCeti.Amenable G`) under
every topological group topology, via `Group.HasSubexponentialGrowth.amenable`. -/
theorem amenable_of_fg_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) [TopologicalSpace G] [IsTopologicalGroup G] :
    TauCeti.Amenable G := by
  have : HasSubexponentialGrowth G := HasSubexponentialGrowth.of_fg_isVirtuallyNilpotent h
  exact HasSubexponentialGrowth.amenable

end WolfVirtuallyNilpotent

/-! ### 2. Growth Dichotomy for Finitely Generated Virtually Free Groups -/

section VirtuallyFreeDichotomy

/-- **Growth Trichotomy for Finitely Generated Virtually Free Groups**: for any finitely generated
virtually free group `G` with finite generating set `S`, `G` falls into one of three regimes:
`(a)` `G` is finite and `wordGrowth S ~ 1`;
`(b)` `G` is infinite virtually cyclic and `wordGrowth S ~ (fun n ↦ n)`;
`(c)` `G` has exponential word growth and `wordGrowth S ~ (fun n ↦ 2 ^ n)`. -/
theorem virtuallyFree_growth_trichotomy {G : Type*} [Group G] [Group.FG G] [IsVirtuallyFree G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    (Finite G ∧ GrowthEquiv (wordGrowth S) (fun _ ↦ 1)) ∨
      (Infinite G ∧ IsVirtuallyCyclic G ∧ GrowthEquiv (wordGrowth S) (fun n ↦ n)) ∨
      (HasExponentialGrowth G ∧ GrowthEquiv (wordGrowth S) (fun n ↦ 2 ^ n)) := by
  obtain ⟨H, r, hFI, ⟨e⟩⟩ := (isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin G).mp inferInstance
  rcases r with _ | _ | m
  · have : Subsingleton H := e.symm.toEquiv.subsingleton
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    have hcard : Nat.card G ≠ 0 := by
      rw [← H.card_mul_index]
      exact mul_ne_zero Nat.card_pos.ne' hFI.index_ne_zero
    have hfin : Finite G := Nat.finite_of_card_ne_zero hcard
    exact Or.inl ⟨hfin, (finite_iff_growthEquiv_one hS).mp hfin⟩
  · let eZ : Multiplicative ℤ ≃* H :=
      (@FreeGroup.mulEquivIntOfUnique (Fin 1) inferInstance).symm.trans e
    have hCyc : IsCyclic H := isCyclic_of_surjective eZ.toMonoidHom eZ.surjective
    have hVC : IsVirtuallyCyclic G := ⟨H, hCyc, hFI⟩
    by_cases hfin : Finite G
    · exact Or.inl ⟨hfin, (finite_iff_growthEquiv_one hS).mp hfin⟩
    · have : Infinite G := not_finite_iff_infinite.mp hfin
      exact Or.inr (Or.inl ⟨inferInstance, hVC,
        growthEquiv_wordGrowth_of_isVirtuallyCyclic_of_infinite hS⟩)
  · have hexpF : HasExponentialGrowth (FreeGroup (Fin (m + 2))) :=
      hasExponentialGrowth_freeGroup_iff.mpr (by simp)
    have hexpH : HasExponentialGrowth H := (hasExponentialGrowth_congr e).mp hexpF
    have hexpG : HasExponentialGrowth G := (hasExponentialGrowth_iff_of_finiteIndex H).mp hexpH
    exact Or.inr (Or.inr ⟨hexpG,
      one_lt_growthRate_iff_growthEquiv_two_pow.mp ((hasExponentialGrowth_iff.mp hexpG).2 S hS)⟩)

/-- Pairwise mutual exclusivity of the three growth regimes (`wordGrowth S ~ 1`,
`wordGrowth S ~ (fun n ↦ n)`, and `wordGrowth S ~ (fun n ↦ 2 ^ n)`) over any finite subset `S`. -/
theorem virtuallyFree_growth_disjoint {G : Type*} [Group G] (S : Finset G) :
    ¬ (GrowthEquiv (wordGrowth S) (fun _ ↦ 1) ∧ GrowthEquiv (wordGrowth S) (fun n ↦ n)) ∧
      ¬ (GrowthEquiv (wordGrowth S) (fun _ ↦ 1) ∧ GrowthEquiv (wordGrowth S) (fun n ↦ 2 ^ n)) ∧
      ¬ (GrowthEquiv (wordGrowth S) (fun n ↦ n) ∧ GrowthEquiv (wordGrowth S) (fun n ↦ 2 ^ n)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h0, h1⟩
    have hpow : GrowthEquiv (fun n ↦ n ^ 0) (fun n ↦ n ^ 1) := by
      simpa only [pow_zero, pow_one] using h0.symm.trans h1
    exact absurd (growthEquiv_pow_iff.mp hpow) (by decide)
  · rintro ⟨h0, hexp⟩
    have hbad : GrowthEquiv (fun n ↦ 2 ^ n) (fun n ↦ n ^ 0) := by
      simpa only [pow_zero] using hexp.symm.trans h0
    exact not_growthEquiv_exp_pow (by decide : 2 ≤ 2) 0 hbad
  · rintro ⟨h1, hexp⟩
    have hbad : GrowthEquiv (fun n ↦ 2 ^ n) (fun n ↦ n ^ 1) := by
      simpa only [pow_one] using hexp.symm.trans h1
    exact not_growthEquiv_exp_pow (by decide : 2 ≤ 2) 1 hbad

/-- **No Intermediate Growth for Virtually Free Groups**: no virtually free group has intermediate
word growth (`HasIntermediateGrowth G` already includes `Group.FG G` via
`HasSubexponentialGrowth G`). -/
theorem not_hasIntermediateGrowth_of_isVirtuallyFree {G : Type*} [Group G] [IsVirtuallyFree G] :
    ¬ HasIntermediateGrowth G := by
  intro hint
  obtain ⟨hsub, hnotPoly⟩ := hasIntermediateGrowth_iff.mp hint
  obtain ⟨hFG, _⟩ := hasSubexponentialGrowth_iff.mp hsub
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
  rcases virtuallyFree_growth_trichotomy hS with ⟨hfin, _⟩ | ⟨_, hVC, _⟩ | ⟨hexp, _⟩
  · exact hnotPoly inferInstance
  · exact hnotPoly (HasPolynomialGrowth.of_fg_isVirtuallyNilpotent hVC.isVirtuallyNilpotent)
  · exact @HasSubexponentialGrowth.not_hasExponentialGrowth G _ hsub hexp

/-- For every virtually free group `G`, finite generating set `S` of `G`, and degree `2 ≤ d`,
`wordGrowth S` is not growth-equivalent to `fun n ↦ n ^ d`. -/
theorem not_growthEquiv_pow_of_isVirtuallyFree {G : Type*} [Group G] [IsVirtuallyFree G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) {d : ℕ} (hd : 2 ≤ d) :
    ¬ GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d) := by
  intro hpow
  have : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  rcases virtuallyFree_growth_trichotomy hS with ⟨_, h0⟩ | ⟨_, _, h1⟩ | ⟨_, hexp⟩
  · have h0d : GrowthEquiv (fun n ↦ n ^ 0) (fun n ↦ n ^ d) := by
      simpa only [pow_zero] using h0.symm.trans hpow
    have := growthEquiv_pow_iff.mp h0d
    omega
  · have h1d : GrowthEquiv (fun n ↦ n ^ 1) (fun n ↦ n ^ d) := by
      simpa only [pow_one] using h1.symm.trans hpow
    have := growthEquiv_pow_iff.mp h1d
    omega
  · exact not_growthEquiv_exp_pow (by decide : 2 ≤ 2) d (hexp.symm.trans hpow)

end VirtuallyFreeDichotomy

end Group

namespace TauCeti.HeisenbergGroup

open scoped commutatorElement

/-! ### 3. Fact Instances and Structural Invariants of `HeisenbergGroup` -/

/-- `Fact` instance certifying that `stdGenFinset` generates `HeisenbergGroup ℤ`, enabling
seamless `Group.WithWordDist` metric synthesis. -/
instance instFactClosureStdGenFinset :
    Fact (Subgroup.closure (stdGenFinset : Set (HeisenbergGroup ℤ)) = ⊤) :=
  ⟨closure_stdGenFinset_eq_top⟩

/-- Over any infinite type `R`, `HeisenbergGroup R` is infinite. -/
instance instInfinite {R : Type*} [Infinite R] : Infinite (HeisenbergGroup R) :=
  equivProd.infinite_iff.mpr inferInstance

/-- Over any ring `R` without nonzero `ℕ`-torsion (`[NoZeroSMulDivisors ℕ R]`),
`HeisenbergGroup R` is multiplicatively torsion-free. -/
instance instIsMulTorsionFree {R : Type*} [Ring R] [NoZeroSMulDivisors ℕ R] :
    IsMulTorsionFree (HeisenbergGroup R) where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} _ hab := by
    have hx : a.x = b.x := by
      have h := congrArg HeisenbergGroup.x hab
      rw [pow_eq, pow_eq] at h
      exact smul_right_injective R hn h
    have hy : a.y = b.y := by
      have h := congrArg HeisenbergGroup.y hab
      rw [pow_eq, pow_eq] at h
      exact smul_right_injective R hn h
    have hz : a.z = b.z := by
      have h := congrArg HeisenbergGroup.z hab
      rw [pow_eq, pow_eq, hx, hy] at h
      exact smul_right_injective R hn (add_right_cancel h)
    exact HeisenbergGroup.ext hx hy hz

/-- The integer Heisenberg group `HeisenbergGroup ℤ` is non-abelian (`⁅X, Y⁆ = Z ≠ 1`). -/
theorem not_isMulCommutative_int : ¬ IsMulCommutative (HeisenbergGroup ℤ) := by
  intro _
  have h1 : ⁅stdGenX, stdGenY⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  rw [commutatorElement_stdGenX_stdGenY] at h1
  have hz := congrArg HeisenbergGroup.z h1
  simp at hz

end TauCeti.HeisenbergGroup

namespace Group

/-! ### 4. Quasi-Isometric Rigidity and Five-Way Canonical Separation -/

section QuasiIsometricRigidity

/-- `Fact` instance certifying that `freeAbelianStdGenFinset d` generates
`Fin d → Multiplicative ℤ`, enabling seamless `Group.WithWordDist` metric synthesis. -/
instance instFactClosureFreeAbelianStdGenFinset (d : ℕ) :
    Fact (Subgroup.closure (freeAbelianStdGenFinset d : Set (Fin d → Multiplicative ℤ)) = ⊤) :=
  ⟨closure_freeAbelianStdGenFinset_eq_top d⟩

/-- **Quasi-Isometric Rank Rigidity of Free Abelian Groups**: the word-metric spaces of
`Fin d₁ → Multiplicative ℤ` and `Fin d₂ → Multiplicative ℤ` over their standard bases are
quasi-isometric if and only if `d₁ = d₂`. -/
theorem isQuasiIsometric_withWordDist_freeAbelian_iff {d₁ d₂ : ℕ} :
    Metric.IsQuasiIsometric
        (WithWordDist (freeAbelianStdGenFinset d₁ : Set (Fin d₁ → Multiplicative ℤ)))
        (WithWordDist (freeAbelianStdGenFinset d₂ : Set (Fin d₂ → Multiplicative ℤ))) ↔
      d₁ = d₂ :=
  ⟨fun hqi ↦ growthEquiv_wordGrowth_freeAbelianStdGenFinset_iff.mp
      (GrowthEquiv.of_isQuasiIsometric_withWordDist hqi),
    fun h ↦ h ▸ Metric.IsQuasiIsometric.refl _⟩

/-- **Heisenberg vs. Free Abelian Non-Quasi-Isometry**: for every `d ≠ 4`, the word-metric space of
`TauCeti.HeisenbergGroup ℤ` is not quasi-isometric to `Fin d → Multiplicative ℤ` because their
word-growth degrees (`4` vs. `d`) disagree. -/
theorem not_isQuasiIsometric_heisenberg_freeAbelian {d : ℕ} (hd : d ≠ 4) :
    ¬ Metric.IsQuasiIsometric
        (WithWordDist (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ)))
        (WithWordDist (freeAbelianStdGenFinset d : Set (Fin d → Multiplicative ℤ))) :=
  fun hqi ↦ TauCeti.HeisenbergGroup.not_growthEquiv_wordGrowth_stdGenFinset_pow hd
    ((GrowthEquiv.of_isQuasiIsometric_withWordDist hqi).trans
      (growthEquiv_wordGrowth_freeAbelianStdGenFinset d))

/-- **Nilpotent vs. Abelian Non-Quasi-Isometry at Equal Hirsch Length (`3`)**: although both
`TauCeti.HeisenbergGroup ℤ` and `Fin 3 → Multiplicative ℤ` are torsion-free polycyclic groups of
Hirsch length `3`, their word-metric spaces are not quasi-isometric (`n ^ 4` vs. `n ^ 3`). -/
theorem not_isQuasiIsometric_heisenberg_freeAbelian_three :
    ¬ Metric.IsQuasiIsometric
        (WithWordDist (TauCeti.HeisenbergGroup.stdGenFinset : Set (TauCeti.HeisenbergGroup ℤ)))
        (WithWordDist (freeAbelianStdGenFinset 3 : Set (Fin 3 → Multiplicative ℤ))) :=
  not_isQuasiIsometric_heisenberg_freeAbelian (by decide)

end QuasiIsometricRigidity

section CanonicalSeparation

/-- **Canonical Regime 1 (`Multiplicative (ZMod 2)`)**: nontrivial, finite, of polynomial word
growth, with degree-`0` word growth `wordGrowth Finset.univ ~ 1`. -/
theorem growthRegime_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Finite (Multiplicative (ZMod 2)) ∧
      HasPolynomialGrowth (Multiplicative (ZMod 2)) ∧
      GrowthEquiv (wordGrowth (Finset.univ : Finset (Multiplicative (ZMod 2)))) (fun _ ↦ 1) :=
  ⟨inferInstance, inferInstance, inferInstance,
    (finite_iff_growthEquiv_one (by simp)).mp inferInstance⟩

/-- **Canonical Regime 2 (`DihedralGroup 0`)**: infinite, non-abelian, virtually cyclic, virtually
nilpotent, not nilpotent, of polynomial word growth, with degree-`1` word growth
`wordGrowth {sr 0, sr 1} ~ (fun n ↦ n)`. -/
theorem growthRegime_dihedralGroup_zero :
    Infinite (DihedralGroup 0) ∧
      ¬ IsMulCommutative (DihedralGroup 0) ∧
      IsVirtuallyCyclic (DihedralGroup 0) ∧
      IsVirtuallyNilpotent (DihedralGroup 0) ∧
      ¬ IsNilpotent (DihedralGroup 0) ∧
      HasPolynomialGrowth (DihedralGroup 0) ∧
      GrowthEquiv
        (wordGrowth ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Finset (DihedralGroup 0)))
        (fun n ↦ n) := by
  have hVC : IsVirtuallyCyclic (DihedralGroup 0) :=
    ⟨TauCeti.dihedralRotations 0, TauCeti.isCyclic_dihedralRotations 0, inferInstance⟩
  have hVN : IsVirtuallyNilpotent (DihedralGroup 0) := hVC.isVirtuallyNilpotent
  exact ⟨inferInstance, DihedralGroup.not_isMulCommutative_zero, hVC, hVN,
    DihedralGroup.not_isNilpotent_zero, HasPolynomialGrowth.of_fg_isVirtuallyNilpotent hVN,
    growthEquiv_wordGrowth_dihedralGroup_zero_sr⟩

/-- **Canonical Regime 3 (`TauCeti.HeisenbergGroup ℤ`)**: infinite, torsion-free, non-abelian,
nilpotent, of polynomial word growth, with homogeneous quartic growth `n ^ 4` strictly exceeding
cubic growth `n ^ 3`. -/
theorem growthRegime_heisenbergGroup_int :
    Infinite (TauCeti.HeisenbergGroup ℤ) ∧
      IsMulTorsionFree (TauCeti.HeisenbergGroup ℤ) ∧
      ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℤ) ∧
      IsNilpotent (TauCeti.HeisenbergGroup ℤ) ∧
      HasPolynomialGrowth (TauCeti.HeisenbergGroup ℤ) ∧
      GrowthEquiv (wordGrowth TauCeti.HeisenbergGroup.stdGenFinset) (fun n ↦ n ^ 4) ∧
      ¬ GrowthEquiv (wordGrowth TauCeti.HeisenbergGroup.stdGenFinset) (fun n ↦ n ^ 3) :=
  ⟨inferInstance, inferInstance, TauCeti.HeisenbergGroup.not_isMulCommutative_int, inferInstance,
    inferInstance, TauCeti.HeisenbergGroup.growthEquiv_wordGrowth_stdGenFinset,
    TauCeti.HeisenbergGroup.not_growthEquiv_wordGrowth_stdGenFinset_pow (by decide)⟩

/-- **Canonical Regime 4 (Lamplighter `(ℤ/2ℤ) ≀ ℤ`)**: finitely generated, solvable (metabelian),
elementary amenable, not polycyclic, of exponential word growth, and not of polynomial word
growth. -/
theorem growthRegime_lamplighter :
    let L := StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    Group.FG L ∧
      Group.IsSolvable L ∧
      IsElementaryAmenable L ∧
      ¬ IsPolycyclic L ∧
      HasExponentialGrowth L ∧
      ¬ HasPolynomialGrowth L := by
  obtain ⟨hFG, _, hSolv, hEA, hNotPoly, hExp⟩ :=
    StandardRestrictedWreathProduct.lamplighter_package
  exact ⟨hFG, hSolv, hEA, hNotPoly, hExp,
    fun hPoly ↦ @HasPolynomialGrowth.not_hasExponentialGrowth _ _ hPoly hExp⟩

/-- **Canonical Regime 5 (`FreeGroup (Fin 2)`)**: finitely generated, virtually free, without
counting-measure Følner sets (`¬ TauCeti.HasFoelnerSets`), of exponential word growth, with exact
Fekete growth rate `3` on its standard basis. -/
theorem growthRegime_freeGroup_two :
    Group.FG (FreeGroup (Fin 2)) ∧
      IsVirtuallyFree (FreeGroup (Fin 2)) ∧
      ¬ TauCeti.HasFoelnerSets (FreeGroup (Fin 2)) ∧
      HasExponentialGrowth (FreeGroup (Fin 2)) ∧
      growthRate (FreeGroup.stdGenFinset (Fin 2)) = 3 := by
  have hFG : Group.FG (FreeGroup (Fin 2)) :=
    Group.fg_iff'.mpr ⟨(FreeGroup.stdGenFinset (Fin 2)).card, FreeGroup.stdGenFinset (Fin 2), rfl,
      FreeGroup.closure_stdGenFinset_eq_top (Fin 2)⟩
  have hNotFoelner : ¬ TauCeti.HasFoelnerSets (FreeGroup (Fin 2)) := fun hF ↦ by
    let : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
    have : DiscreteTopology (FreeGroup (Fin 2)) := discreteTopology_bot _
    exact TauCeti.not_amenable_freeGroup (TauCeti.Amenable.of_hasFoelnerSets hF)
  have hRate : growthRate (FreeGroup.stdGenFinset (Fin 2)) = 3 := by
    rw [FreeGroup.growthRate_stdGenFinset (by simp)]
    norm_num
  exact ⟨hFG, inferInstance, hNotFoelner, inferInstance, hRate⟩

end CanonicalSeparation

end Group

end
