module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Averaging
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction

/-!
# Cohomological Dimension, Virtual Cohomological Dimension, and Borel–Serre Invariants

For a discrete group `G` and a commutative ring `R`, the `R`-cohomological dimension
`cd_R(G) ∈ ℕ∞` is the least `d` above which `groupCohomology M k = H^k(G, M)` vanishes for all
`M : Rep R G`. By Serre's theorem, nontrivial torsion forces `cd_ℤ(G) = ⊤` via `2`-periodic
cohomology of finite cyclic subgroups. For arithmetic groups such as `SL_n(𝓞_K)` and `GL_n(𝓞_K)`,
Serre (1971) introduced the virtual cohomological dimension `vcd(G)` over torsion-free
finite-index subgroups, and Borel–Serre (1973) determined `vcd` via symmetric spaces and Tits
buildings.

## Main declarations

* `Algebra.KTheory.VirtualCohomDim.HasCohomologicalDimLE`,
  `Algebra.KTheory.VirtualCohomDim.HasIntegralCohomDimLE`,
  `Algebra.KTheory.VirtualCohomDim.HasRationalCohomDimLE`,
  `Algebra.KTheory.VirtualCohomDim.HasVirtualCohomDimLE`,
  `Algebra.KTheory.VirtualCohomDim.virtualCohomDim`: `cd` and `vcd` invariants on
  `groupCohomology`.
* `Algebra.KTheory.VirtualCohomDim.hasCohomologicalDimLE_subgroup`,
  `Algebra.KTheory.VirtualCohomDim.hasVirtualCohomDimLE_iff_of_finiteIndex`,
  `Algebra.KTheory.VirtualCohomDim.isTorsionFree_of_hasIntegralCohomDimLE`,
  `Algebra.KTheory.VirtualCohomDim.hasRationalCohomDimLE_of_hasVirtualCohomDimLE`: Shapiro
  monotonicity, finite-index `vcd` invariance, Serre's torsion-free necessity, and rational
  transfer vanishing.
* `Algebra.KTheory.VirtualCohomDim.hasIntegralCohomDimLE_multiplicative_int`,
  `Algebra.KTheory.VirtualCohomDim.borelSerreVcdSL`,
  `Algebra.KTheory.VirtualCohomDim.borelSerreVcdGL`,
  `Algebra.KTheory.VirtualCohomDim.borelSerreVcdGL_eq_add_unitsRank`: exact `cd_ℤ(ℤ) = 1`,
  Borel–Serre dimension formulas, determinant additivity, and rank-one arithmetic evaluations.

## Source correspondence

* Literature: J.-P. Serre, *Cohomologie des groupes discrets*, Ann. of Math. Studies 70 (1971),
  §1; A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. 48 (1973),
  §8–§11; K. S. Brown, *Cohomology of Groups*, Springer GTM 87 (1982), Ch. VIII, §2–§3.
-/

public section

namespace PaperLib.Algebra.KTheory.VirtualCohomDim

open CategoryTheory Limits Module NumberField NumberField.InfinitePlace Rep

universe u

/-! ## 1. Cohomological and Virtual Cohomological Dimension on Genuine `groupCohomology` -/

section Definitions

/-- A group `G` has `R`-cohomological dimension at most `d` (`cd_R(G) ≤ d`) if
`groupCohomology M k` is a subsingleton in every degree `k > d` and for every `M : Rep R G`. -/
def HasCohomologicalDimLE (R : Type u) [CommRing R] (G : Type u) [Group G] (d : ℕ) : Prop :=
  ∀ (k : ℕ), d < k → ∀ (M : Rep.{u} R G), Subsingleton (groupCohomology M k)

/-- The `R`-cohomological dimension `cd_R(G) ∈ ℕ∞` (`⊤` when unbounded). -/
noncomputable def cohomologicalDim (R : Type u) [CommRing R] (G : Type u) [Group G] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | HasCohomologicalDimLE R G d})

/-- Universe-polymorphic integral cohomological dimension bound `cd_ℤ(G) ≤ d` over `ULift ℤ`. -/
def HasIntegralCohomDimLE (G : Type u) [Group G] (d : ℕ) : Prop :=
  HasCohomologicalDimLE (ULift.{u} ℤ) G d

/-- Universe-polymorphic integral cohomological dimension `cd_ℤ(G) ∈ ℕ∞`. -/
noncomputable def integralCohomDim (G : Type u) [Group G] : ℕ∞ :=
  cohomologicalDim (ULift.{u} ℤ) G

/-- Universe-polymorphic rational cohomological dimension bound `cd_ℚ(G) ≤ d` over `ULift ℚ`. -/
def HasRationalCohomDimLE (G : Type u) [Group G] (d : ℕ) : Prop :=
  HasCohomologicalDimLE (ULift.{u} ℚ) G d

/-- Universe-polymorphic rational cohomological dimension `cd_ℚ(G) ∈ ℕ∞`. -/
noncomputable def rationalCohomDim (G : Type u) [Group G] : ℕ∞ :=
  cohomologicalDim (ULift.{u} ℚ) G

/-- Serre's virtual cohomological dimension bound `vcd(G) ≤ d`: there exists a finite-index
torsion-free subgroup `H ≤ G` satisfying `HasIntegralCohomDimLE H d`. -/
def HasVirtualCohomDimLE (G : Type u) [Group G] (d : ℕ) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsMulTorsionFree H ∧ HasIntegralCohomDimLE H d

/-- The virtual cohomological dimension `vcd(G) ∈ ℕ∞` over torsion-free finite-index subgroups. -/
noncomputable def virtualCohomDim (G : Type u) [Group G] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | HasVirtualCohomDimLE G d})

/-- Monotonicity of `HasCohomologicalDimLE` in the degree bound `d`. -/
theorem HasCohomologicalDimLE.mono {R G : Type u} [CommRing R] [Group G] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasCohomologicalDimLE R G d₁) : HasCohomologicalDimLE R G d₂ :=
  fun k hk M ↦ h k (lt_of_le_of_lt hd hk) M

/-- Monotonicity of `HasIntegralCohomDimLE` in `d`. -/
theorem HasIntegralCohomDimLE.mono {G : Type u} [Group G] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasIntegralCohomDimLE G d₁) : HasIntegralCohomDimLE G d₂ :=
  HasCohomologicalDimLE.mono hd h

/-- Monotonicity of `HasRationalCohomDimLE` in `d`. -/
theorem HasRationalCohomDimLE.mono {G : Type u} [Group G] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasRationalCohomDimLE G d₁) : HasRationalCohomDimLE G d₂ :=
  HasCohomologicalDimLE.mono hd h

/-- Monotonicity of `HasVirtualCohomDimLE` in `d`. -/
theorem HasVirtualCohomDimLE.mono {G : Type u} [Group G] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasVirtualCohomDimLE G d₁) : HasVirtualCohomDimLE G d₂ := by
  rcases h with ⟨H, hfi, htf, hcd⟩
  exact ⟨H, hfi, htf, hcd.mono hd⟩

/-- Characterization of `HasCohomologicalDimLE R G d` via `Limits.IsZero` in degrees `k > d`. -/
theorem hasCohomologicalDimLE_iff_isZero {R G : Type u} [CommRing R] [Group G] {d : ℕ} :
    HasCohomologicalDimLE R G d ↔
      ∀ (k : ℕ), d < k → ∀ (M : Rep.{u} R G), IsZero (groupCohomology M k) := by
  refine ⟨fun h k hk M ↦ ?_, fun h k hk M ↦ ModuleCat.subsingleton_of_isZero (h k hk M)⟩
  have : Subsingleton (groupCohomology M k) := h k hk M
  exact ModuleCat.isZero_of_subsingleton (groupCohomology M k)

/-- Upward dimension shifting (`TauCeti.groupCohomology.dimensionShiftUpIso`) shows vanishing of
`H^{d+1}(G, M)` for all `M : Rep R G` forces vanishing in every degree `k > d`. -/
theorem hasCohomologicalDimLE_iff_succ {R G : Type u} [CommRing R] [Group G] {d : ℕ} :
    HasCohomologicalDimLE R G d ↔
      ∀ (M : Rep.{u} R G), Subsingleton (groupCohomology M (d + 1)) := by
  rw [hasCohomologicalDimLE_iff_isZero]
  refine ⟨fun h M ↦ ModuleCat.subsingleton_of_isZero (h (d + 1) (Nat.lt_succ_self d) M),
    fun h ↦ ?_⟩
  suffices hall : ∀ (m : ℕ) (M : Rep.{u} R G), IsZero (groupCohomology M (d + m + 1)) by
    intro k hk M
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
    exact hall m M
  intro m
  induction m with
  | zero =>
    intro M
    have : Subsingleton (groupCohomology M (d + 1)) := h M
    simpa only [Nat.add_zero] using ModuleCat.isZero_of_subsingleton (groupCohomology M (d + 1))
  | succ m ih =>
    intro M
    rw [show d + (m + 1) + 1 = d + m + 2 by omega]
    exact (TauCeti.groupCohomology.isZero_dimensionShiftUp_iff M (d + m)).mp
      (ih (dimensionShiftUp M))

private lemma sInf_cast_le_nat_iff {P : ℕ → Prop} (hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → P a → P b)
    (d : ℕ) : sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | P n}) ≤ (d : ℕ∞) ↔ P d := by
  refine ⟨fun hle ↦ ?_, fun hd ↦ sInf_le ⟨d, hd, rfl⟩⟩
  have hlt : sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | P n}) < ((d + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self d))
  obtain ⟨_, ⟨m, hmP, rfl⟩, hmlt⟩ := sInf_lt_iff.mp hlt
  exact hmono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hmlt)) hmP

private lemma sInf_cast_eq_nat_iff {P : ℕ → Prop} (hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → P a → P b)
    (d : ℕ) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | P n}) = (d : ℕ∞) ↔
      P d ∧ ∀ e : ℕ, e < d → ¬ P e := by
  refine ⟨fun heq ↦ ?_, fun ⟨hd, hmin⟩ ↦ le_antisymm ((sInf_cast_le_nat_iff hmono d).mpr hd) ?_⟩
  · refine ⟨(sInf_cast_le_nat_iff hmono d).mp (le_of_eq heq), fun e he hpe ↦ ?_⟩
    exact Nat.not_le_of_lt he (Nat.cast_le.mp (heq ▸ (sInf_cast_le_nat_iff hmono e).mpr hpe))
  · refine le_sInf ?_
    rintro _ ⟨e, heP, rfl⟩
    rw [Nat.cast_le]
    by_contra hlt
    exact hmin e (Nat.lt_of_not_ge hlt) heP

private lemma sInf_cast_congr {P Q : ℕ → Prop} (h : ∀ d : ℕ, P d ↔ Q d) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | P n}) =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | Q n}) := by
  have aux : ∀ {A B : ℕ → Prop}, (∀ d, B d → A d) →
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | A n}) ≤
        sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | B n}) := fun hAB ↦
    le_sInf fun _ ⟨d, hd, hcast⟩ ↦ hcast ▸ sInf_le ⟨d, hAB d hd, rfl⟩
  exact le_antisymm (aux fun d ↦ (h d).mpr) (aux fun d ↦ (h d).mp)

/-- Exact order characterization: `cohomologicalDim R G ≤ d ↔ HasCohomologicalDimLE R G d`. -/
@[scoped simp]
theorem cohomologicalDim_le_nat_iff {R G : Type u} [CommRing R] [Group G] {d : ℕ} :
    cohomologicalDim R G ≤ (d : ℕ∞) ↔ HasCohomologicalDimLE R G d :=
  sInf_cast_le_nat_iff (fun _ _ hab h ↦ h.mono hab) d

/-- Exact equality characterization for finite `cohomologicalDim`. -/
theorem cohomologicalDim_eq_nat_iff {R G : Type u} [CommRing R] [Group G] {d : ℕ} :
    cohomologicalDim R G = (d : ℕ∞) ↔
      HasCohomologicalDimLE R G d ∧ ∀ e : ℕ, e < d → ¬ HasCohomologicalDimLE R G e :=
  sInf_cast_eq_nat_iff (fun _ _ hab h ↦ h.mono hab) d

/-- Infinite `cohomologicalDim` characterization (`cohomologicalDim R G = ⊤`). -/
theorem cohomologicalDim_eq_top_iff {R G : Type u} [CommRing R] [Group G] :
    cohomologicalDim R G = ⊤ ↔ ∀ d : ℕ, ¬ HasCohomologicalDimLE R G d := by
  rw [cohomologicalDim, sInf_eq_top]
  exact ⟨fun h d hd ↦ ENat.natCast_ne_top d (h (d : ℕ∞) ⟨d, hd, rfl⟩),
    fun h _ ⟨d, hd, hcast⟩ ↦ (h d hd).elim⟩

/-- Order characterization for `virtualCohomDim`. -/
@[scoped simp]
theorem virtualCohomDim_le_nat_iff {G : Type u} [Group G] {d : ℕ} :
    virtualCohomDim G ≤ (d : ℕ∞) ↔ HasVirtualCohomDimLE G d :=
  sInf_cast_le_nat_iff (fun _ _ hab h ↦ h.mono hab) d

/-- Equality characterization for finite `virtualCohomDim`. -/
theorem virtualCohomDim_eq_nat_iff {G : Type u} [Group G] {d : ℕ} :
    virtualCohomDim G = (d : ℕ∞) ↔
      HasVirtualCohomDimLE G d ∧ ∀ e : ℕ, e < d → ¬ HasVirtualCohomDimLE G e :=
  sInf_cast_eq_nat_iff (fun _ _ hab h ↦ h.mono hab) d

end Definitions

/-! ## 2. Change of Scalars, Group Isomorphisms, Shapiro Monotonicity, and `vcd` Invariance -/

section ChangeOfScalarsAndGroups

/-- Restriction of scalars of an `S`-linear `G`-representation `M` along `φ : R →+* S`, retaining
the underlying additive group `M.V` and `G`-action. -/
def restrictScalarsRep {R S G : Type u} [CommRing R] [CommRing S] [Group G]
    (φ : R →+* S) (M : Rep.{u} S G) : Rep.{u} R G :=
  let _ : Module R M.V := Module.compHom M.V φ
  Rep.of
    { toFun := fun g ↦
        { toFun := M.ρ g
          map_add' := map_add (M.ρ g)
          map_smul' := fun r x ↦ map_smul (M.ρ g) (φ r) x }
      map_one' := LinearMap.ext fun x ↦ LinearMap.congr_fun (map_one M.ρ) x
      map_mul' := fun g h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun (map_mul M.ρ g h) x }

private lemma inhomogeneousCochains_d_restrictScalarsRep {R S G : Type u} [CommRing R]
    [CommRing S] [Group G] (φ : R →+* S) (M : Rep.{u} S G) (n : ℕ) (f : (Fin n → G) → M.V) :
    (inhomogeneousCochains.d (restrictScalarsRep φ M) n).hom f =
      (inhomogeneousCochains.d M n).hom f := by
  funext g
  simp only [inhomogeneousCochains.d_hom_apply]
  refine congrArg ((M.ρ (g 0)) (f fun i ↦ g i.succ) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hcast : φ ((-1 : R) ^ ((j : ℕ) + 1)) = (-1 : S) ^ ((j : ℕ) + 1) := by
    rw [map_pow, map_neg, map_one]
  change φ ((-1 : R) ^ ((j : ℕ) + 1)) • f (Fin.contractNth j (· * ·) g) =
    (-1 : S) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)
  rw [hcast]

private lemma cocycle_class_zero_iff_coboundary {R G : Type u} [CommRing R] [Group G]
    (M : Rep.{u} R G) (n : ℕ) (c : groupCohomology.cocycles M (n + 1)) :
    groupCohomology.π M (n + 1) c = 0 ↔
      ∃ y : (Fin n → G) → M.V, (inhomogeneousCochains.d M n).hom y =
        groupCohomology.iCocycles M (n + 1) c := by
  have hprev : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
  have hstep : ∀ y : (Fin n → G) → M.V,
      groupCohomology.iCocycles M (n + 1)
          ((groupCohomology.inhomogeneousCochains M).toCycles n (n + 1) y) =
        (inhomogeneousCochains.d M n).hom y := fun y ↦
    ((groupCohomology.inhomogeneousCochains M).moduleCat_iCycles_toCycles_apply
      (n := n + 1) n y).trans
      (congrArg (fun ψ ↦ ψ.hom y) (groupCohomology.inhomogeneousCochains.d_def M n))
  refine ((groupCohomology.inhomogeneousCochains M).moduleCat_homologyπ_eq_zero_iff
    hprev c).trans ⟨fun ⟨y, hy⟩ ↦ ⟨y, (hstep y).symm.trans
      (congrArg (groupCohomology.iCocycles M (n + 1)) hy)⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  apply (groupCohomology.inhomogeneousCochains M).moduleCat_iCycles_injective
  exact (hstep y).trans hy

private lemma subsingleton_groupCohomology_of_restrictScalarsRep {R S G : Type u} [CommRing R]
    [CommRing S] [Group G] (φ : R →+* S) (M : Rep.{u} S G) (n : ℕ)
    (hsub : Subsingleton (groupCohomology (restrictScalarsRep φ M) (n + 1))) :
    Subsingleton (groupCohomology M (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using groupCohomology_induction_on with
  | h c =>
    let f : (Fin (n + 1) → G) → M.V := groupCohomology.iCocycles M (n + 1) c
    have hdf : (inhomogeneousCochains.d M (n + 1)).hom f = 0 :=
      (congrArg (fun ψ ↦ ψ.hom f)
        (groupCohomology.inhomogeneousCochains.d_def M (n + 1))).symm.trans
        ((groupCohomology.inhomogeneousCochains M).moduleCat_d_iCycles_apply
          (n := n + 1) (n + 2) c)
    have hdf' : (inhomogeneousCochains.d (restrictScalarsRep φ M) (n + 1)).hom f = 0 :=
      (inhomogeneousCochains_d_restrictScalarsRep φ M (n + 1) f).trans hdf
    let c' := groupCohomology.cocyclesMk (A := restrictScalarsRep φ M) f hdf'
    obtain ⟨y, hy⟩ := (cocycle_class_zero_iff_coboundary (restrictScalarsRep φ M) n c').mp
      (hsub.elim _ 0)
    have hy' : (inhomogeneousCochains.d M n).hom y = f :=
      (inhomogeneousCochains_d_restrictScalarsRep φ M n y).symm.trans
        (hy.trans (groupCohomology.iCocycles_mk (A := restrictScalarsRep φ M) f hdf'))
    exact (cocycle_class_zero_iff_coboundary M n c).mpr ⟨y, hy'⟩

/-- Change of coefficient ring along `φ : R →+* S` preserves cohomological dimension bounds
(`cd_S(G) ≤ cd_R(G)`). -/
theorem hasCohomologicalDimLE_of_ringHom {R S G : Type u} [CommRing R] [CommRing S] [Group G]
    (φ : R →+* S) {d : ℕ} (h : HasCohomologicalDimLE R G d) :
    HasCohomologicalDimLE S G d := by
  intro k hk M
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le d |>.trans_lt hk))
  exact subsingleton_groupCohomology_of_restrictScalarsRep φ M n
    (h (n + 1) hk (restrictScalarsRep φ M))

/-- Universal integral dominance (`cd_R(G) ≤ cd_ℤ(G)`): `HasIntegralCohomDimLE G d` implies
`HasCohomologicalDimLE R G d` for every commutative ring `R` in the same universe. -/
theorem hasCohomologicalDimLE_of_hasIntegralCohomDimLE {G : Type u} [Group G] (R : Type u)
    [CommRing R] {d : ℕ} (h : HasIntegralCohomDimLE G d) : HasCohomologicalDimLE R G d :=
  hasCohomologicalDimLE_of_ringHom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) h

/-- Integral cohomological dimension bounds imply rational cohomological dimension bounds. -/
theorem hasRationalCohomDimLE_of_hasIntegralCohomDimLE {G : Type u} [Group G] {d : ℕ}
    (h : HasIntegralCohomDimLE G d) : HasRationalCohomDimLE G d :=
  hasCohomologicalDimLE_of_hasIntegralCohomDimLE (ULift.{u} ℚ) h

/-- On `Type 0` groups, `HasIntegralCohomDimLE G d` agrees with `HasCohomologicalDimLE ℤ G d`. -/
theorem hasIntegralCohomDimLE_iff_int {G : Type} [Group G] {d : ℕ} :
    HasIntegralCohomDimLE G d ↔ HasCohomologicalDimLE ℤ G d :=
  ⟨hasCohomologicalDimLE_of_ringHom ULift.ringEquiv.toRingHom,
    hasCohomologicalDimLE_of_ringHom ULift.ringEquiv.symm.toRingHom⟩

/-- On `Type 0` groups, `HasRationalCohomDimLE G d` agrees with `HasCohomologicalDimLE ℚ G d`. -/
theorem hasRationalCohomDimLE_iff_rat {G : Type} [Group G] {d : ℕ} :
    HasRationalCohomDimLE G d ↔ HasCohomologicalDimLE ℚ G d :=
  ⟨hasCohomologicalDimLE_of_ringHom ULift.ringEquiv.toRingHom,
    hasCohomologicalDimLE_of_ringHom ULift.ringEquiv.symm.toRingHom⟩

/-- Every subsingleton group has integral cohomological dimension at most `0`. -/
theorem hasIntegralCohomDimLE_zero_of_subsingleton (G : Type u) [Group G] [Subsingleton G] :
    HasIntegralCohomDimLE G 0 := by
  intro k hk M
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton M n)

/-- The trivial group `PUnit` satisfies `HasIntegralCohomDimLE PUnit 0`. -/
theorem hasIntegralCohomDimLE_punit : HasIntegralCohomDimLE PUnit.{u + 1} 0 :=
  hasIntegralCohomDimLE_zero_of_subsingleton PUnit.{u + 1}

private lemma hasCohomologicalDimLE_of_mulEquiv {R G₁ G₂ : Type u} [CommRing R] [Group G₁]
    [Group G₂] (e : G₁ ≃* G₂) {d : ℕ} (h : HasCohomologicalDimLE R G₁ d) :
    HasCohomologicalDimLE R G₂ d := by
  intro k hk M
  let iso := groupCohomology.mapIso (A := M) (B := Rep.res e.toMonoidHom M) e
    (LinearEquiv.refl R M) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) k
  have : Subsingleton (groupCohomology (Rep.res e.toMonoidHom M) k) :=
    h k hk (Rep.res e.toMonoidHom M)
  exact iso.symm.toLinearEquiv.toEquiv.subsingleton

/-- Invariance of `HasCohomologicalDimLE` under group isomorphisms `G₁ ≃* G₂`. -/
theorem hasCohomologicalDimLE_iff_of_mulEquiv {R G₁ G₂ : Type u} [CommRing R] [Group G₁]
    [Group G₂] (e : G₁ ≃* G₂) {d : ℕ} :
    HasCohomologicalDimLE R G₁ d ↔ HasCohomologicalDimLE R G₂ d :=
  ⟨hasCohomologicalDimLE_of_mulEquiv e, hasCohomologicalDimLE_of_mulEquiv e.symm⟩

/-- Subgroup monotonicity of `HasCohomologicalDimLE` via Shapiro's lemma
(`groupCohomology.coindIso`). -/
theorem hasCohomologicalDimLE_subgroup {R G : Type u} [CommRing R] [Group G] (H : Subgroup G)
    {d : ℕ} (h : HasCohomologicalDimLE R G d) : HasCohomologicalDimLE R H d := by
  intro k hk M
  have : Subsingleton (groupCohomology (Rep.coind H.subtype M) k) :=
    h k hk (Rep.coind H.subtype M)
  exact (groupCohomology.coindIso M k).symm.toLinearEquiv.toEquiv.subsingleton

/-- Subgroup monotonicity for integral cohomological dimension (`H ≤ G → cd_ℤ(H) ≤ d`). -/
theorem hasIntegralCohomDimLE_subgroup {G : Type u} [Group G] (H : Subgroup G) {d : ℕ}
    (h : HasIntegralCohomDimLE G d) : HasIntegralCohomDimLE H d :=
  hasCohomologicalDimLE_subgroup H h

/-- Monotonicity of `HasIntegralCohomDimLE` along any injective group homomorphism `H →* G`. -/
theorem hasIntegralCohomDimLE_of_injective {H G : Type u} [Group H] [Group G] {f : H →* G}
    (hf : Function.Injective f) {d : ℕ} (h : HasIntegralCohomDimLE G d) :
    HasIntegralCohomDimLE H d :=
  (hasCohomologicalDimLE_iff_of_mulEquiv (MonoidHom.ofInjective hf)).mpr
    (hasCohomologicalDimLE_subgroup f.range h)

/-- Invariance of `HasVirtualCohomDimLE` under group isomorphisms `G₁ ≃* G₂`. -/
theorem hasVirtualCohomDimLE_iff_of_mulEquiv {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {d : ℕ} :
    HasVirtualCohomDimLE G₁ d ↔ HasVirtualCohomDimLE G₂ d := by
  have aux : ∀ {A B : Type u} [Group A] [Group B] (f : A ≃* B),
      HasVirtualCohomDimLE A d → HasVirtualCohomDimLE B d := by
    intro A B _ _ f ⟨H, hfi, htf, hcd⟩
    let H' : Subgroup B := H.comap f.symm.toMonoidHom
    let eH : H' ≃* H :=
      { toFun := fun x ↦ ⟨f.symm x.1, x.2⟩
        invFun := fun y ↦ ⟨f y.1, by simp [H']⟩
        left_inv := fun x ↦ Subtype.ext (f.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (f.symm_apply_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f.symm x.1 y.1) }
    exact ⟨H', inferInstance, Function.Injective.isMulTorsionFree eH.toMonoidHom eH.injective,
      (hasCohomologicalDimLE_iff_of_mulEquiv eH.symm).mp hcd⟩
  exact ⟨aux e, aux e.symm⟩

/-- Invariance of `virtualCohomDim` under group isomorphisms `G₁ ≃* G₂`. -/
theorem virtualCohomDim_eq_of_mulEquiv {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : virtualCohomDim G₁ = virtualCohomDim G₂ :=
  sInf_cast_congr fun _ ↦ hasVirtualCohomDimLE_iff_of_mulEquiv e

/-- Subgroup monotonicity of `HasVirtualCohomDimLE` via `H.subgroupOf K` (`H ⊓ K`). -/
theorem hasVirtualCohomDimLE_subgroup {G : Type u} [Group G] (K : Subgroup G) {d : ℕ}
    (h : HasVirtualCohomDimLE G d) : HasVirtualCohomDimLE K d := by
  rcases h with ⟨H, hfi, htf, hcd⟩
  let L : Subgroup K := H.subgroupOf K
  let ι : L →* H :=
    { toFun := fun x ↦ ⟨(x.1 : G), x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hι : Function.Injective ι := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : H ↦ (z : G)) hxy))
  exact ⟨L, inferInstance, Function.Injective.isMulTorsionFree ι hι,
    hasIntegralCohomDimLE_of_injective hι hcd⟩

/-- Monotonicity of `HasVirtualCohomDimLE` along any injective group homomorphism `K →* G`. -/
theorem hasVirtualCohomDimLE_of_injective {K G : Type u} [Group K] [Group G] {f : K →* G}
    (hf : Function.Injective f) {d : ℕ} (h : HasVirtualCohomDimLE G d) :
    HasVirtualCohomDimLE K d :=
  (hasVirtualCohomDimLE_iff_of_mulEquiv (MonoidHom.ofInjective hf)).mpr
    (hasVirtualCohomDimLE_subgroup f.range h)

/-- Serre's finite-index subgroup invariance for `HasVirtualCohomDimLE`: if `K ≤ G` has finite
index, then `HasVirtualCohomDimLE K d ↔ HasVirtualCohomDimLE G d`. -/
theorem hasVirtualCohomDimLE_iff_of_finiteIndex {G : Type u} [Group G] (K : Subgroup G)
    [K.FiniteIndex] {d : ℕ} :
    HasVirtualCohomDimLE K d ↔ HasVirtualCohomDimLE G d := by
  refine ⟨fun ⟨L, hfiL, htfL, hcdL⟩ ↦ ?_, hasVirtualCohomDimLE_subgroup K⟩
  let L' : Subgroup G := L.map K.subtype
  have hle : L' ≤ K := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hsub : L'.subgroupOf K = L := by
    ext x
    simp only [L', Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hrel : L'.relIndex K ≠ 0 := by
    rw [Subgroup.relIndex, hsub]
    exact hfiL.index_ne_zero
  have hfiL' : L'.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index hle]
    exact mul_ne_zero hrel K.index_ne_zero⟩
  let eL : L ≃* L' := L.equivMapOfInjective K.subtype K.subtype_injective
  exact ⟨L', hfiL', Function.Injective.isMulTorsionFree eL.symm.toMonoidHom eL.symm.injective,
    (hasCohomologicalDimLE_iff_of_mulEquiv eL).mp hcdL⟩

/-- Serre's finite-index invariance of virtual cohomological dimension: for every finite-index
subgroup `K ≤ G`, `virtualCohomDim K = virtualCohomDim G`. -/
theorem virtualCohomDim_eq_of_finiteIndex {G : Type u} [Group G] (K : Subgroup G)
    [K.FiniteIndex] : virtualCohomDim K = virtualCohomDim G :=
  sInf_cast_congr fun _ ↦ hasVirtualCohomDimLE_iff_of_finiteIndex K

end ChangeOfScalarsAndGroups

/-! ## 3. Serre's Torsion-Free Necessity Theorem -/

section SerreTorsionFreeNecessity

private local instance instFintypeULiftMultiplicativeZMod (m : ℕ) [NeZero m] :
    Fintype (ULift.{u} (Multiplicative (ZMod m))) :=
  Fintype.ofEquiv (Multiplicative (ZMod m)) Equiv.ulift.symm

private lemma zpowers_generator_ulift_zmod (m : ℕ) [NeZero m]
    (x : ULift.{u} (Multiplicative (ZMod m))) :
    x ∈ Subgroup.zpowers (ULift.up (Multiplicative.ofAdd (1 : ZMod m))) := by
  refine ⟨(x.down.toAdd.val : ℤ), ULift.ext ?_⟩
  change Multiplicative.ofAdd ((x.down.toAdd.val : ℤ) • (1 : ZMod m)) = x.down
  simp only [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma card_ulift_multiplicative_zmod (m : ℕ) [NeZero m] :
    Fintype.card (ULift.{u} (Multiplicative (ZMod m))) = m := by
  rw [Fintype.card_congr Equiv.ulift, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- A finite cyclic group `ULift (Multiplicative (ZMod m))` of order `m ≥ 2` satisfies
`¬ HasIntegralCohomDimLE (ULift (Multiplicative (ZMod m))) d` for all `d : ℕ`, witnessed by
`2`-periodic even cohomology `H^{2(d+1)}(C_m, ℤ) ≅ ℤ/mℤ`. -/
theorem not_hasIntegralCohomDimLE_ulift_zmod {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    ¬ HasIntegralCohomDimLE (ULift.{u} (Multiplicative (ZMod m))) d := by
  intro hd
  have : NeZero m := ⟨by omega⟩
  let C := ULift.{u} (Multiplicative (ZMod m))
  let γ : C := ULift.up (Multiplicative.ofAdd (1 : ZMod m))
  have hγ : ∀ x : C, x ∈ Subgroup.zpowers γ := zpowers_generator_ulift_zmod m
  let A : Rep.{u} (ULift.{u} ℤ) C := Rep.trivial (ULift.{u} ℤ) C (ULift.{u} ℤ)
  let k : ℕ := 2 * (d + 1)
  have hk_lt : d < k := by omega
  have : NeZero k := ⟨by omega⟩
  have hk_even : Even k := ⟨d + 1, by ring⟩
  have hsub : Subsingleton (groupCohomology A k) := hd k hk_lt A
  have hx0_mem : (ULift.up (1 : ℤ) : A) ∈
      LinearMap.ker (Rep.applyAsHom A γ - 𝟙 A).hom.toLinearMap := by
    rw [LinearMap.mem_ker]
    change A.ρ γ (ULift.up (1 : ℤ)) - ULift.up (1 : ℤ) = 0
    simp [A]
  let x₀ : LinearMap.ker (Rep.applyAsHom A γ - 𝟙 A).hom.toLinearMap :=
    ⟨ULift.up (1 : ℤ), hx0_mem⟩
  obtain ⟨y, hy⟩ := (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A γ hγ k
    hk_even x₀).mp (hsub.elim _ 0)
  have hnorm : A.norm.asHom.hom.toLinearMap y = ULift.up ((m : ℤ) * y.down) := by
    change A.norm.asHom.hom y = ULift.up ((m : ℤ) * y.down)
    rw [Rep.norm_apply]
    simp only [Representation.norm, LinearMap.sum_apply]
    have htriv : ∀ c : C, A.ρ c y = y := fun _ ↦ rfl
    simp only [htriv, Finset.sum_const, Finset.card_univ]
    rw [card_ulift_multiplicative_zmod]
    exact ULift.ext (nsmul_eq_mul m y.down)
  have h1 : (m : ℤ) * y.down = 1 := congrArg ULift.down (hy.symm.trans hnorm).symm
  have hm1 : m = 1 := Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ⟨y.down, h1.symm⟩)
  omega

private noncomputable def uliftZModToGroup {G : Type u} [Group G] (g : G)
    (hfin : IsOfFinOrder g) : ULift.{u} (Multiplicative (ZMod (orderOf g))) →* G where
  toFun x := g ^ x.down.toAdd.val
  map_one' := by
    have : NeZero (orderOf g) := ⟨hfin.orderOf_pos.ne'⟩
    change g ^ (0 : ZMod (orderOf g)).val = 1
    simp
  map_mul' x y := by
    have : NeZero (orderOf g) := ⟨hfin.orderOf_pos.ne'⟩
    change g ^ (x.down.toAdd + y.down.toAdd).val =
      g ^ x.down.toAdd.val * g ^ y.down.toAdd.val
    rw [ZMod.val_add, pow_mod_orderOf, pow_add]

private lemma uliftZModToGroup_injective {G : Type u} [Group G] (g : G) (hfin : IsOfFinOrder g) :
    Function.Injective (uliftZModToGroup g hfin) := by
  have : NeZero (orderOf g) := ⟨hfin.orderOf_pos.ne'⟩
  intro x y hxy
  change g ^ x.down.toAdd.val = g ^ y.down.toAdd.val at hxy
  have hmod := pow_eq_pow_iff_modEq.mp hxy
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt x.down.toAdd),
    Nat.mod_eq_of_lt (ZMod.val_lt y.down.toAdd)] at hmod
  exact ULift.ext (Multiplicative.toAdd.injective (ZMod.val_injective (orderOf g) hmod))

/-- **Serre's Torsion-Free Necessity Theorem** (Serre 1971, §1.4; Brown 1982, Ch. VIII, Cor. 2.5):
every group `G` of finite integral cohomological dimension (`HasIntegralCohomDimLE G d`) is
torsion-free (`IsMulTorsionFree G`). -/
theorem isTorsionFree_of_hasIntegralCohomDimLE {G : Type u} [Group G] {d : ℕ}
    (hd : HasIntegralCohomDimLE G d) : IsMulTorsionFree G := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro g hg1 hfin
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
  exact not_hasIntegralCohomDimLE_ulift_zmod (by omega) d
    (hasIntegralCohomDimLE_of_injective (uliftZModToGroup_injective g hfin) hd)

/-- Because `HasIntegralCohomDimLE G d` forces `G` to be torsion-free, `(⊤ : Subgroup G)`
witnesses `HasVirtualCohomDimLE G d`. -/
theorem hasVirtualCohomDimLE_of_hasIntegralCohomDimLE {G : Type u} [Group G] {d : ℕ}
    (hd : HasIntegralCohomDimLE G d) : HasVirtualCohomDimLE G d := by
  have : IsMulTorsionFree G := isTorsionFree_of_hasIntegralCohomDimLE hd
  exact ⟨⊤, inferInstance,
    Function.Injective.isMulTorsionFree (⊤ : Subgroup G).subtype (⊤ : Subgroup G).subtype_injective,
    hasIntegralCohomDimLE_subgroup ⊤ hd⟩

/-- No nontrivial finite group has finite integral cohomological dimension. -/
theorem not_hasIntegralCohomDimLE_of_finite_nontrivial (G : Type u) [Group G] [Finite G]
    [Nontrivial G] (d : ℕ) : ¬ HasIntegralCohomDimLE G d := by
  intro hd
  have htf : IsMulTorsionFree G := isTorsionFree_of_hasIntegralCohomDimLE hd
  rw [isMulTorsionFree_iff_not_isOfFinOrder] at htf
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  exact htf hg1 (isOfFinOrder_of_finite g)

/-- Every finite group `G` satisfies `HasVirtualCohomDimLE G 0`, witnessed by `(⊥ ≤ G)`. -/
theorem hasVirtualCohomDimLE_zero_of_finite (G : Type u) [Group G] [Finite G] :
    HasVirtualCohomDimLE G 0 := by
  have htfBot : IsMulTorsionFree (⊥ : Subgroup G) := by
    rw [isMulTorsionFree_iff_not_isOfFinOrder]
    exact fun x hx1 ↦ (hx1 (Subsingleton.elim x 1)).elim
  exact ⟨⊥, inferInstance, htfBot, hasIntegralCohomDimLE_zero_of_subsingleton (⊥ : Subgroup G)⟩

/-- Every finite group `G` satisfies `virtualCohomDim G = 0`. -/
@[scoped simp]
theorem virtualCohomDim_eq_zero_of_finite (G : Type u) [Group G] [Finite G] :
    virtualCohomDim G = 0 := by
  simpa using virtualCohomDim_le_nat_iff.mpr (hasVirtualCohomDimLE_zero_of_finite G)

end SerreTorsionFreeNecessity

/-! ## 4. Corestriction-Restriction Transfer and Rational Cohomological Dimension -/

section RationalTransfer

private lemma isUnit_ulift_rat_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : ULift.{u} ℚ) :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ Nat.cast_ne_zero.mpr hn (congrArg ULift.down h0)

/-- Every finite group `G` has rational cohomological dimension `0` (`HasRationalCohomDimLE G 0`),
by Maschke–corestriction averaging in positive degrees. -/
theorem hasRationalCohomDimLE_of_finite (G : Type u) [Group G] [Finite G] :
    HasRationalCohomDimLE G 0 := by
  intro k hk M
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact groupCohomology.subsingleton_of_isUnit_natCard M
    (isUnit_ulift_rat_of_ne_zero Nat.card_pos.ne') n

/-- Every finite group `G` satisfies `rationalCohomDim G = 0`. -/
@[scoped simp]
theorem rationalCohomDim_eq_zero_of_finite (G : Type u) [Group G] [Finite G] :
    rationalCohomDim G = 0 := by
  simpa [rationalCohomDim] using
    cohomologicalDim_le_nat_iff.mpr (hasRationalCohomDimLE_of_finite G)

/-- Corestriction-restriction transfer descent (`cor ∘ res = [G : H] • id`): if `H ≤ G` has finite
index, `(H.index : R)` is a unit in `R`, and `HasCohomologicalDimLE R H d`, then
`HasCohomologicalDimLE R G d`. -/
theorem hasCohomologicalDimLE_of_finiteIndex_of_isUnit_index {R G : Type u} [CommRing R] [Group G]
    (H : Subgroup G) (hu : IsUnit (H.index : R)) {d : ℕ}
    (hd : HasCohomologicalDimLE R H d) : HasCohomologicalDimLE R G d := by
  intro k hk M
  have hsubH : Subsingleton (groupCohomology (Rep.res H.subtype M) k) :=
    hd k hk (Rep.res H.subtype M)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hsmul : (H.index : R) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero H (hsubH.elim _ 0)
  rcases hu with ⟨u, hu_eq⟩
  rw [← hu_eq] at hsmul
  simpa [smul_smul] using congrArg ((↑u⁻¹ : R) • ·) hsmul

/-- Finite-index subgroup invariance of rational cohomological dimension bounds: if `H ≤ G` has
finite index, then `HasRationalCohomDimLE H d ↔ HasRationalCohomDimLE G d`. -/
theorem hasRationalCohomDimLE_iff_of_finiteIndex {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] {d : ℕ} :
    HasRationalCohomDimLE H d ↔ HasRationalCohomDimLE G d :=
  ⟨hasCohomologicalDimLE_of_finiteIndex_of_isUnit_index H
      (isUnit_ulift_rat_of_ne_zero H.index_ne_zero),
    hasCohomologicalDimLE_subgroup H⟩

/-- **Rational Transfer Vanishing Theorem**: virtual cohomological dimension bounds dominate
rational cohomological dimension bounds (`HasVirtualCohomDimLE G d → HasRationalCohomDimLE G d`). -/
theorem hasRationalCohomDimLE_of_hasVirtualCohomDimLE {G : Type u} [Group G] {d : ℕ}
    (hvcd : HasVirtualCohomDimLE G d) : HasRationalCohomDimLE G d := by
  rcases hvcd with ⟨H, hfi, _, hcdH⟩
  exact (hasRationalCohomDimLE_iff_of_finiteIndex H).mp
    (hasRationalCohomDimLE_of_hasIntegralCohomDimLE hcdH)

/-- Rational separation witness: `HasRationalCohomDimLE (Multiplicative (ZMod 2)) 0`. -/
theorem hasRationalCohomDimLE_multiplicative_zmod_two :
    HasRationalCohomDimLE (Multiplicative (ZMod 2)) 0 :=
  hasRationalCohomDimLE_of_finite (Multiplicative (ZMod 2))

/-- Integral separation witness: `¬ HasIntegralCohomDimLE (Multiplicative (ZMod 2)) d` for all
`d : ℕ`. -/
theorem not_hasIntegralCohomDimLE_multiplicative_zmod_two (d : ℕ) :
    ¬ HasIntegralCohomDimLE (Multiplicative (ZMod 2)) d := by
  have : Nontrivial (Multiplicative (ZMod 2)) := Multiplicative.toAdd.symm.nontrivial
  exact not_hasIntegralCohomDimLE_of_finite_nontrivial (Multiplicative (ZMod 2)) d

end RationalTransfer

/-! ## 5. Length-One Projective Presentations and Exact Cohomology of the Infinite Cyclic Group -/

section InfiniteCyclicCohomology

/-- General length-one resolution criterion (Serre 1971, §1.1; Brown 1982, Ch. VIII, Prop. 2.1):
if `0 ⟶ P₁ ⟶ P₀ ⟶ R ⟶ 0` is a short exact sequence in `Rep R G` with `P₁`, `P₀` projective,
then `HasCohomologicalDimLE R G 1`. -/
theorem hasCohomologicalDimLE_one_of_shortExact_projective {R G : Type u} [CommRing R] [Group G]
    {P₁ P₀ : Rep.{u} R G} [Projective P₁] [Projective P₀]
    (f : P₁ ⟶ P₀) (g : P₀ ⟶ Rep.trivial R G R) (hfg : f ≫ g = 0)
    (hSE : (ShortComplex.mk f g hfg).ShortExact) :
    HasCohomologicalDimLE R G 1 := by
  intro k hk M
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
  let S : ShortComplex (Rep.{u} R G) := ShortComplex.mk f g hfg
  let P : ProjectiveResolution (Rep.trivial R G R) := hSE.projectiveResolution
  let K : CochainComplex (ModuleCat.{u} R) ℕ := P.complex.linearYonedaObj R M
  have : Subsingleton (K.X (n + 2)) :=
    subsingleton_of_forall_eq 0 fun φ ↦ (S.isZero_resolutionComplex_X_add_two n).eq_of_src φ 0
  have hEx : K.ExactAt (n + 2) :=
    (HomologicalComplex.exactAt_iff K (n + 2)).mpr
      (ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton (K.X (n + 2))))
  exact ModuleCat.subsingleton_of_isZero
    (((HomologicalComplex.exactAt_iff_isZero_homology K (n + 2)).mp hEx).of_iso
      (groupCohomologyIso M (n + 2) P))

private noncomputable def infiniteCyclicGen : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)

private noncomputable def infiniteCyclicDiff (R : Type) [CommRing R] :
    Rep.leftRegular R (Multiplicative ℤ) ⟶ Rep.leftRegular R (Multiplicative ℤ) :=
  Rep.applyAsHom (Rep.leftRegular R (Multiplicative ℤ)) infiniteCyclicGen -
    𝟙 (Rep.leftRegular R (Multiplicative ℤ))

private noncomputable def infiniteCyclicAug (R : Type) [CommRing R] :
    Rep.leftRegular R (Multiplicative ℤ) ⟶ Rep.trivial R (Multiplicative ℤ) R :=
  Rep.leftRegularHom (Rep.trivial R (Multiplicative ℤ) R) (1 : R)

private lemma infiniteCyclicDiff_single (R : Type) [CommRing R] (m : ℤ) (r : R) :
    (infiniteCyclicDiff R).hom (MonoidAlgebra.single (Multiplicative.ofAdd m) r) =
      MonoidAlgebra.single (Multiplicative.ofAdd (m + 1)) r -
        MonoidAlgebra.single (Multiplicative.ofAdd m) r := by
  have hρ : (Rep.applyAsHom (Rep.leftRegular R (Multiplicative ℤ)) infiniteCyclicGen).hom
      (MonoidAlgebra.single (Multiplicative.ofAdd m) r) =
      MonoidAlgebra.single (infiniteCyclicGen * Multiplicative.ofAdd m) r :=
    (Representation.ofMulAction_single (k := R) infiniteCyclicGen
      (Multiplicative.ofAdd m) r).trans (by rw [smul_eq_mul])
  have hmul : infiniteCyclicGen * Multiplicative.ofAdd m = Multiplicative.ofAdd (m + 1) := by
    rw [infiniteCyclicGen, ← ofAdd_add, add_comm]
  change (Rep.applyAsHom (Rep.leftRegular R (Multiplicative ℤ)) infiniteCyclicGen).hom
      (MonoidAlgebra.single (Multiplicative.ofAdd m) r) -
      MonoidAlgebra.single (Multiplicative.ofAdd m) r = _
  rw [hρ, hmul]

private lemma infiniteCyclicDiff_coeff (R : Type) [CommRing R]
    (x : MonoidAlgebra R (Multiplicative ℤ)) (m : ℤ) :
    ((infiniteCyclicDiff R).hom x).coeff (Multiplicative.ofAdd (m + 1)) =
      x.coeff (Multiplicative.ofAdd m) - x.coeff (Multiplicative.ofAdd (m + 1)) := by
  classical
  have hx : x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
    simpa [Finsupp.sum] using x.sum_coeff_single.symm
  conv_lhs => rw [hx]
  have hsum_coeff : (∑ g ∈ x.coeff.support,
      (infiniteCyclicDiff R).hom (MonoidAlgebra.single g (x.coeff g))).coeff
        (Multiplicative.ofAdd (m + 1)) =
      ∑ g ∈ x.coeff.support, ((infiniteCyclicDiff R).hom
        (MonoidAlgebra.single g (x.coeff g))).coeff (Multiplicative.ofAdd (m + 1)) := by simp
  rw [map_sum, hsum_coeff]
  have hterm : ∀ g : Multiplicative ℤ,
      ((infiniteCyclicDiff R).hom (MonoidAlgebra.single g (x.coeff g))).coeff
          (Multiplicative.ofAdd (m + 1)) =
        (if g = Multiplicative.ofAdd m then x.coeff g else 0) -
          (if g = Multiplicative.ofAdd (m + 1) then x.coeff g else 0) := by
    intro g
    have hshift : (Multiplicative.ofAdd (g.toAdd + 1) = Multiplicative.ofAdd (m + 1)) ↔
        g = Multiplicative.ofAdd m := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      exact Multiplicative.toAdd.injective (add_right_cancel (congrArg Multiplicative.toAdd h))
    conv_lhs => rw [show g = Multiplicative.ofAdd g.toAdd from rfl, infiniteCyclicDiff_single]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.coe_sub,
      Pi.sub_apply, Finsupp.single_apply, hshift, ofAdd_toAdd]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hsupp : ∀ z : Multiplicative ℤ,
      (if z ∈ x.coeff.support then x.coeff z else 0) = x.coeff z := fun z ↦ by
    split_ifs with hz
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hz).symm
  rw [hsupp, hsupp]

private lemma infiniteCyclicDiff_injective (R : Type) [CommRing R] :
    Function.Injective (infiniteCyclicDiff R).hom.toLinearMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro (x : MonoidAlgebra R (Multiplicative ℤ)) hx
  rw [LinearMap.mem_ker] at hx
  have hstep : ∀ m : ℤ,
      x.coeff (Multiplicative.ofAdd (m + 1)) = x.coeff (Multiplicative.ofAdd m) := by
    intro m
    have h0 : ((infiniteCyclicDiff R).hom x).coeff (Multiplicative.ofAdd (m + 1)) = 0 := by
      change ((infiniteCyclicDiff R).hom.toLinearMap x).coeff (Multiplicative.ofAdd (m + 1)) = 0
      rw [hx]
      rfl
    rw [infiniteCyclicDiff_coeff] at h0
    exact (sub_eq_zero.mp h0).symm
  have hconst : ∀ m : ℤ,
      x.coeff (Multiplicative.ofAdd m) = x.coeff (Multiplicative.ofAdd 0) := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (hstep k).trans ih
    | pred k ih =>
      have hpred := hstep (-(k : ℤ) - 1)
      rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by omega] at hpred
      exact hpred.symm.trans ih
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset x.coeff.support
  have hzero0 : x.coeff (Multiplicative.ofAdd 0) = 0 :=
    (hconst g₀.toAdd).symm.trans (Finsupp.notMem_support_iff.mp hg₀)
  ext g
  simpa using (hconst g.toAdd).trans hzero0

private lemma infiniteCyclicDiff_comp_aug (R : Type) [CommRing R] :
    infiniteCyclicDiff R ≫ infiniteCyclicAug R = 0 := by
  refine (Rep.leftRegularHomEquiv (Rep.trivial R (Multiplicative ℤ) R)).injective ?_
  change (infiniteCyclicAug R).hom ((infiniteCyclicDiff R).hom (MonoidAlgebra.single 1 1)) = 0
  rw [show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl, infiniteCyclicDiff_single,
    map_sub]
  simp [infiniteCyclicAug]

private lemma single_sub_one_mem_range_infiniteCyclicDiff (R : Type) [CommRing R]
    (m : ℤ) (r : R) :
    MonoidAlgebra.single (Multiplicative.ofAdd m) r - MonoidAlgebra.single 1 r ∈
      LinearMap.range (infiniteCyclicDiff R).hom.toLinearMap := by
  induction m using Int.induction_on with
  | zero =>
    rw [show Multiplicative.ofAdd (0 : ℤ) = 1 from rfl, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hstep : MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℤ) + 1)) r -
        MonoidAlgebra.single 1 r =
        (MonoidAlgebra.single (Multiplicative.ofAdd (k : ℤ)) r - MonoidAlgebra.single 1 r) +
          (infiniteCyclicDiff R).hom (MonoidAlgebra.single (Multiplicative.ofAdd (k : ℤ)) r) := by
      rw [infiniteCyclicDiff_single]
      abel
    rw [hstep]
    exact Submodule.add_mem _ ih ⟨MonoidAlgebra.single (Multiplicative.ofAdd (k : ℤ)) r, rfl⟩
  | pred k ih =>
    have hstep : MonoidAlgebra.single (Multiplicative.ofAdd (-(k : ℤ) - 1)) r -
        MonoidAlgebra.single 1 r =
        (MonoidAlgebra.single (Multiplicative.ofAdd (-(k : ℤ))) r - MonoidAlgebra.single 1 r) -
          (infiniteCyclicDiff R).hom
            (MonoidAlgebra.single (Multiplicative.ofAdd (-(k : ℤ) - 1)) r) := by
      rw [infiniteCyclicDiff_single, show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by omega]
      abel
    rw [hstep]
    exact Submodule.sub_mem _ ih
      ⟨MonoidAlgebra.single (Multiplicative.ofAdd (-(k : ℤ) - 1)) r, rfl⟩

private lemma infiniteCyclicSES_shortExact (R : Type) [CommRing R] :
    (ShortComplex.mk (infiniteCyclicDiff R) (infiniteCyclicAug R)
      (infiniteCyclicDiff_comp_aug R)).ShortExact := by
  let S := ShortComplex.mk (infiniteCyclicDiff R) (infiniteCyclicAug R)
    (infiniteCyclicDiff_comp_aug R)
  have hexact : S.Exact := by
    apply (forget₂ (Rep R (Multiplicative ℤ)) (ModuleCat R)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun
        (congrArg (fun φ ↦ φ.hom.toLinearMap) (infiniteCyclicDiff_comp_aug R)) x
    · intro (x : MonoidAlgebra R (Multiplicative ℤ)) hx
      rw [LinearMap.mem_ker] at hx
      have hx_sum : x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
        simpa [Finsupp.sum] using x.sum_coeff_single.symm
      have hsum0 : ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
        have haug : (infiniteCyclicAug R).hom.toLinearMap x =
            ∑ g ∈ x.coeff.support, x.coeff g := by
          conv_lhs => rw [hx_sum]
          rw [map_sum]
          exact Finset.sum_congr rfl fun g _ ↦ by simp [infiniteCyclicAug]
        exact haug.symm.trans hx
      have hsingle_sum :
          ∑ g ∈ x.coeff.support, MonoidAlgebra.single (1 : Multiplicative ℤ) (x.coeff g) =
            MonoidAlgebra.single (1 : Multiplicative ℤ) (∑ g ∈ x.coeff.support, x.coeff g) := by
        simpa only [MonoidAlgebra.singleAddHom_apply] using
          (map_sum (MonoidAlgebra.singleAddHom (1 : Multiplicative ℤ))
            (fun g ↦ x.coeff g) x.coeff.support).symm
      have hdecomp : x = ∑ g ∈ x.coeff.support,
          (MonoidAlgebra.single g (x.coeff g) - MonoidAlgebra.single 1 (x.coeff g)) := by
        rw [Finset.sum_sub_distrib, ← hx_sum, hsingle_sum, hsum0,
          MonoidAlgebra.single_zero, sub_zero]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun g _ ↦
        single_sub_one_mem_range_infiniteCyclicDiff R g.toAdd (x.coeff g)
  exact
    { exact := hexact
      mono_f := (Rep.mono_iff_injective S.f).mpr (infiniteCyclicDiff_injective R)
      epi_g := (Rep.epi_iff_surjective S.g).mpr fun r ↦
        ⟨MonoidAlgebra.single 1 r, by simp [infiniteCyclicAug, S]⟩ }

/-- For every commutative ring `R : Type`, the infinite cyclic group `Multiplicative ℤ` has
`R`-cohomological dimension at most `1`. -/
theorem hasCohomologicalDimLE_multiplicative_int (R : Type) [CommRing R] :
    HasCohomologicalDimLE R (Multiplicative ℤ) 1 :=
  hasCohomologicalDimLE_one_of_shortExact_projective
    (infiniteCyclicDiff R) (infiniteCyclicAug R) (infiniteCyclicDiff_comp_aug R)
    (infiniteCyclicSES_shortExact R)

/-- The infinite cyclic group `Multiplicative ℤ` satisfies
`HasIntegralCohomDimLE (Multiplicative ℤ) 1`. -/
theorem hasIntegralCohomDimLE_multiplicative_int :
    HasIntegralCohomDimLE (Multiplicative ℤ) 1 :=
  hasCohomologicalDimLE_multiplicative_int (ULift.{0} ℤ)

/-- For every nontrivial commutative ring `R : Type`, `H^1(Multiplicative ℤ, R) ≅ Hom(ℤ, R) ≅ R`
is nontrivial, so `¬ HasCohomologicalDimLE R (Multiplicative ℤ) 0`. -/
theorem not_hasCohomologicalDimLE_zero_multiplicative_int (R : Type) [CommRing R] [Nontrivial R] :
    ¬ HasCohomologicalDimLE R (Multiplicative ℤ) 0 := by
  intro h0
  let A : Rep R (Multiplicative ℤ) := Rep.trivial R (Multiplicative ℤ) R
  have : Subsingleton (groupCohomology A 1) := h0 1 Nat.one_pos A
  have hhomSub : Subsingleton (Additive (Multiplicative ℤ) →+ A) :=
    (groupCohomology.H1IsoOfIsTrivial A).symm.toLinearEquiv.toEquiv.subsingleton
  let φ : Additive (Multiplicative ℤ) →+ A :=
    { toFun := fun z ↦ (Multiplicative.toAdd (Additive.toMul z)) • (1 : R)
      map_zero' := by simp
      map_add' := fun x y ↦ by
        change (Multiplicative.toAdd (Additive.toMul x * Additive.toMul y)) • (1 : R) = _
        rw [toAdd_mul, add_zsmul] }
  have hval := congrArg (fun f : Additive (Multiplicative ℤ) →+ A ↦
    f (Additive.ofMul (Multiplicative.ofAdd 1))) (hhomSub.elim φ 0)
  simp [φ] at hval

/-- The infinite cyclic group does not have integral cohomological dimension `0`. -/
theorem not_hasIntegralCohomDimLE_zero_multiplicative_int :
    ¬ HasIntegralCohomDimLE (Multiplicative ℤ) 0 :=
  not_hasCohomologicalDimLE_zero_multiplicative_int (ULift.{0} ℤ)

/-- Nor does `Multiplicative ℤ` have virtual cohomological dimension `0`, by rational transfer. -/
theorem not_hasVirtualCohomDimLE_zero_multiplicative_int :
    ¬ HasVirtualCohomDimLE (Multiplicative ℤ) 0 :=
  fun hvcd ↦ not_hasCohomologicalDimLE_zero_multiplicative_int (ULift.{0} ℚ)
    (hasRationalCohomDimLE_of_hasVirtualCohomDimLE hvcd)

/-- Exact cohomological and virtual cohomological dimensions of `Multiplicative ℤ`:
`cd_ℤ(ℤ) = cd_ℚ(ℤ) = vcd(ℤ) = 1`. -/
theorem integralCohomDim_multiplicative_int :
    integralCohomDim (Multiplicative ℤ) = 1 ∧
      rationalCohomDim (Multiplicative ℤ) = 1 ∧
      virtualCohomDim (Multiplicative ℤ) = 1 := by
  have hint : integralCohomDim (Multiplicative ℤ) = (1 : ℕ) :=
    cohomologicalDim_eq_nat_iff.mpr ⟨hasIntegralCohomDimLE_multiplicative_int, fun e he ↦
      Nat.lt_one_iff.mp he ▸ not_hasIntegralCohomDimLE_zero_multiplicative_int⟩
  have hrat : rationalCohomDim (Multiplicative ℤ) = (1 : ℕ) :=
    cohomologicalDim_eq_nat_iff.mpr
      ⟨hasRationalCohomDimLE_of_hasIntegralCohomDimLE hasIntegralCohomDimLE_multiplicative_int,
        fun e he ↦ Nat.lt_one_iff.mp he ▸
          not_hasCohomologicalDimLE_zero_multiplicative_int (ULift.{0} ℚ)⟩
  have hvcd : virtualCohomDim (Multiplicative ℤ) = (1 : ℕ) :=
    virtualCohomDim_eq_nat_iff.mpr
      ⟨hasVirtualCohomDimLE_of_hasIntegralCohomDimLE hasIntegralCohomDimLE_multiplicative_int,
        fun e he ↦ Nat.lt_one_iff.mp he ▸ not_hasVirtualCohomDimLE_zero_multiplicative_int⟩
  simpa using And.intro hint (And.intro hrat hvcd)

end InfiniteCyclicCohomology

/-! ## 6. Borel–Serre Virtual Cohomological Dimension Invariants over Number Fields -/

section BorelSerreInvariants

variable (K : Type*) [Field K] [NumberField K]

/-- Dimension of the Riemannian symmetric space attached to `Res_{K/ℚ} SL_n`:
`r₁ · ((n - 1)(n + 2) / 2) + r₂ · (n² - 1)`. -/
noncomputable def symmetricSpaceDimSL (n : ℕ) : ℕ :=
  nrRealPlaces K * ((n - 1) * (n + 2) / 2) + nrComplexPlaces K * (n ^ 2 - 1)

/-- Dimension `n - 2` of the spherical Tits building of `SL_n(K)` (for `n ≥ 2`). -/
def titsBuildingDimSL (n : ℕ) : ℕ := n - 2

/-- Borel–Serre virtual cohomological dimension formula for `SL_n(𝓞_K)` (Borel–Serre 1973,
Cor. 11.4.3): `symmetricSpaceDimSL K n - (n - 1)`. -/
noncomputable def borelSerreVcdSL (n : ℕ) : ℕ :=
  symmetricSpaceDimSL K n - (n - 1)

/-- Borel–Serre virtual cohomological dimension formula for `GL_n(𝓞_K)` (Borel–Serre 1973,
Thm. 11.4.4): `r₁ · (n(n + 1) / 2) + r₂ · n² - n`. -/
noncomputable def borelSerreVcdGL (n : ℕ) : ℕ :=
  nrRealPlaces K * (n * (n + 1) / 2) + nrComplexPlaces K * (n ^ 2) - n

private lemma two_dvd_sub_one_mul_add_two (n : ℕ) (hn : 1 ≤ n) :
    2 ∣ (n - 1) * (n + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m + 3), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 2), by ring⟩

private lemma tri_eq_sl_dim_add_one (n : ℕ) (hn : 1 ≤ n) :
    n * (n + 1) / 2 = (n - 1) * (n + 2) / 2 + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, show (1 + k) * (1 + k + 1) = k * (1 + k + 2) + 2 by ring,
    Nat.add_div_right _ zero_lt_two]

private lemma places_sum_pos : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Fintype.card_pos

/-- Non-truncation bound `n - 1 ≤ symmetricSpaceDimSL K n` for all `n : ℕ`. -/
theorem sub_one_le_symmetricSpaceDimSL (n : ℕ) :
    n - 1 ≤ symmetricSpaceDimSL K n := by
  by_cases hn2 : 2 ≤ n
  · have ha : n - 1 ≤ (n - 1) * (n + 2) / 2 :=
      (Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_le_mul_left (n - 1) (by omega))
    have hb : n - 1 ≤ n ^ 2 - 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
      have hsq : 2 + k ≤ (2 + k) ^ 2 := by nlinarith
      omega
    have hplaces := places_sum_pos K
    rw [symmetricSpaceDimSL]
    by_cases hr1 : 1 ≤ nrRealPlaces K
    · exact le_trans ha (le_trans (Nat.le_mul_of_pos_left _ hr1) (Nat.le_add_right _ _))
    · exact le_trans hb (le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ _))
  · rw [show n - 1 = 0 by omega]
    exact Nat.zero_le _

/-- **Determinant Extension Additivity**: for `n ≥ 1`, `borelSerreVcdGL K n =
borelSerreVcdSL K n + NumberField.Units.rank K`. -/
theorem borelSerreVcdGL_eq_add_unitsRank {n : ℕ} (hn : 1 ≤ n) :
    borelSerreVcdGL K n = borelSerreVcdSL K n + NumberField.Units.rank K := by
  have htri := tri_eq_sl_dim_add_one n hn
  have hsq : n ^ 2 = (n ^ 2 - 1) + 1 := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    omega
  have hcard : NumberField.Units.rank K = nrRealPlaces K + nrComplexPlaces K - 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hpos := places_sum_pos K
  have hle := sub_one_le_symmetricSpaceDimSL K n
  have hgl : nrRealPlaces K * (n * (n + 1) / 2) + nrComplexPlaces K * (n ^ 2) =
      symmetricSpaceDimSL K n + (nrRealPlaces K + nrComplexPlaces K) := by
    rw [htri, hsq, symmetricSpaceDimSL]
    ring
  rw [borelSerreVcdGL, borelSerreVcdSL, hgl, hcard]
  omega

/-- Base value `n = 1` for `SL_1`: `borelSerreVcdSL K 1 = 0`. -/
@[scoped simp]
theorem borelSerreVcdSL_one : borelSerreVcdSL K 1 = 0 := by
  simp [borelSerreVcdSL, symmetricSpaceDimSL]

/-- Base value `n = 1` for `GL_1`: `borelSerreVcdGL K 1 = NumberField.Units.rank K`. -/
@[scoped simp]
theorem borelSerreVcdGL_one : borelSerreVcdGL K 1 = NumberField.Units.rank K := by
  rw [borelSerreVcdGL_eq_add_unitsRank K le_rfl, borelSerreVcdSL_one, zero_add]

/-- Exact rank-step recursion (`n ≥ 1`): `borelSerreVcdSL K (n + 1) =
borelSerreVcdSL K n + n · [K : ℚ] + Units.rank K`. -/
theorem borelSerreVcdSL_succ {n : ℕ} (hn : 1 ≤ n) :
    borelSerreVcdSL K (n + 1) =
      borelSerreVcdSL K n + n * finrank ℚ K + NumberField.Units.rank K := by
  have hdvd := two_dvd_sub_one_mul_add_two n hn
  have hstep_real : n * (n + 3) / 2 = (n - 1) * (n + 2) / 2 + (n + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left] at hdvd ⊢
    rcases hdvd with ⟨q, hq⟩
    rw [show (1 + k) * (1 + k + 3) = k * (1 + k + 2) + 2 * (1 + k + 1) by ring, hq,
      show 2 * q + 2 * (1 + k + 1) = 2 * (q + (1 + k + 1)) by ring,
      Nat.mul_div_right _ zero_lt_two, Nat.mul_div_right _ zero_lt_two]
  have hstep_cplx : (n + 1) ^ 2 - 1 = (n ^ 2 - 1) + (2 * n + 1) := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    have hexp : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
    omega
  have hdeg : nrRealPlaces K + 2 * nrComplexPlaces K = finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have hurank : NumberField.Units.rank K = nrRealPlaces K + nrComplexPlaces K - 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hpos := places_sum_pos K
  have hle := sub_one_le_symmetricSpaceDimSL K n
  have hsym : symmetricSpaceDimSL K (n + 1) =
      symmetricSpaceDimSL K n + n * finrank ℚ K + (nrRealPlaces K + nrComplexPlaces K) := by
    rw [symmetricSpaceDimSL, Nat.add_sub_cancel, hstep_real, hstep_cplx, symmetricSpaceDimSL,
      ← hdeg]
    ring
  rw [borelSerreVcdSL, Nat.add_sub_cancel, hsym, borelSerreVcdSL, hurank]
  omega

/-- Strict growth of `borelSerreVcdSL K n` in the matrix size `n` on `{n | 1 ≤ n}`. -/
theorem borelSerreVcdSL_lt_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    borelSerreVcdSL K m < borelSerreVcdSL K n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction k with
  | zero =>
    have hmul_pos : 0 < m * finrank ℚ K := Nat.mul_pos hm Module.finrank_pos
    rw [Nat.add_zero, borelSerreVcdSL_succ K hm]
    omega
  | succ k ih =>
    have hstep_pos : 0 < (m + k + 1) * finrank ℚ K := Nat.mul_pos (by omega) Module.finrank_pos
    rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by omega, borelSerreVcdSL_succ K (by omega)]
    omega

/-- Strict growth of `borelSerreVcdGL K n` in the matrix size `n` on `{n | 1 ≤ n}`. -/
theorem borelSerreVcdGL_lt_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    borelSerreVcdGL K m < borelSerreVcdGL K n := by
  rw [borelSerreVcdGL_eq_add_unitsRank K hm, borelSerreVcdGL_eq_add_unitsRank K (by omega)]
  exact Nat.add_lt_add_right (borelSerreVcdSL_lt_of_lt K hm hmn) _

/-- Totally real specialization (`r₂ = 0`, `[IsTotallyReal K]`):
`borelSerreVcdGL K n = finrank ℚ K * (n * (n + 1) / 2) - n`. -/
theorem borelSerreVcdGL_of_isTotallyReal [IsTotallyReal K] (n : ℕ) :
    borelSerreVcdGL K n = finrank ℚ K * (n * (n + 1) / 2) - n := by
  rw [borelSerreVcdGL, IsTotallyReal.nrComplexPlaces_eq_zero K, zero_mul, add_zero,
    IsTotallyReal.finrank K]

/-- Totally real specialization for `SL_n`:
`borelSerreVcdSL K n = finrank ℚ K * ((n - 1) * (n + 2) / 2) - (n - 1)`. -/
theorem borelSerreVcdSL_of_isTotallyReal [IsTotallyReal K] (n : ℕ) :
    borelSerreVcdSL K n = finrank ℚ K * ((n - 1) * (n + 2) / 2) - (n - 1) := by
  rw [borelSerreVcdSL, symmetricSpaceDimSL, IsTotallyReal.nrComplexPlaces_eq_zero K, zero_mul,
    add_zero, IsTotallyReal.finrank K]

/-- Totally complex specialization (`r₁ = 0`, `[IsTotallyComplex K]`):
`borelSerreVcdGL K n = (finrank ℚ K / 2) * n ^ 2 - n`. -/
theorem borelSerreVcdGL_of_isTotallyComplex [IsTotallyComplex K] (n : ℕ) :
    borelSerreVcdGL K n = (finrank ℚ K / 2) * n ^ 2 - n := by
  have hr2 : finrank ℚ K / 2 = nrComplexPlaces K := by
    rw [IsTotallyComplex.finrank K, Nat.mul_div_right _ zero_lt_two]
  rw [borelSerreVcdGL, IsTotallyComplex.nrRealPlaces_eq_zero K, zero_mul, zero_add, hr2]

/-- Totally complex specialization for `SL_n`:
`borelSerreVcdSL K n = (finrank ℚ K / 2) * (n ^ 2 - 1) - (n - 1)`. -/
theorem borelSerreVcdSL_of_isTotallyComplex [IsTotallyComplex K] (n : ℕ) :
    borelSerreVcdSL K n = (finrank ℚ K / 2) * (n ^ 2 - 1) - (n - 1) := by
  have hr2 : finrank ℚ K / 2 = nrComplexPlaces K := by
    rw [IsTotallyComplex.finrank K, Nat.mul_div_right _ zero_lt_two]
  rw [borelSerreVcdSL, symmetricSpaceDimSL, IsTotallyComplex.nrRealPlaces_eq_zero K, zero_mul,
    zero_add, hr2]

/-- Over `ℚ`, `borelSerreVcdSL ℚ n = n * (n - 1) / 2` for every `n ≥ 1`. -/
theorem borelSerreVcdSL_rat {n : ℕ} (hn : 1 ≤ n) :
    borelSerreVcdSL ℚ n = n * (n - 1) / 2 := by
  rw [borelSerreVcdSL_of_isTotallyReal ℚ n, Module.finrank_self, one_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  rcases two_dvd_sub_one_mul_add_two (1 + k) hn with ⟨q, hq⟩
  rw [Nat.add_sub_cancel_left] at hq
  have hprod : (1 + k) * k = 2 * (q - k) := by
    have hle : k ≤ q := by
      have hmul : 2 * k ≤ 2 * q := by
        rw [← hq]
        nlinarith
      omega
    zify [hle] at hq ⊢
    linarith
  rw [hq, hprod, Nat.mul_div_right _ zero_lt_two, Nat.mul_div_right _ zero_lt_two]

/-- Over `ℚ`, `borelSerreVcdGL ℚ n = n * (n - 1) / 2` for every `n ≥ 1`. -/
theorem borelSerreVcdGL_rat {n : ℕ} (hn : 1 ≤ n) :
    borelSerreVcdGL ℚ n = n * (n - 1) / 2 := by
  have hurank0 : NumberField.Units.rank ℚ = 0 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero ℚ, ← IsTotallyReal.finrank ℚ, Module.finrank_self]
  rw [borelSerreVcdGL_eq_add_unitsRank ℚ hn, hurank0, add_zero, borelSerreVcdSL_rat hn]

/-- Exact value for `SL_2(ℤ)`: `borelSerreVcdSL ℚ 2 = 1`. -/
@[scoped simp]
theorem borelSerreVcdSL_rat_two : borelSerreVcdSL ℚ 2 = 1 :=
  borelSerreVcdSL_rat (by decide)

/-- Exact value for `GL_2(ℤ)`: `borelSerreVcdGL ℚ 2 = 1`. -/
@[scoped simp]
theorem borelSerreVcdGL_rat_two : borelSerreVcdGL ℚ 2 = 1 :=
  borelSerreVcdGL_rat (by decide)

/-- Bianchi-group specialization: for an imaginary quadratic field (`[IsTotallyComplex K]` and
`[K : ℚ] = 2`), `borelSerreVcdSL K n = borelSerreVcdGL K n = n * (n - 1)` for `n ≥ 1`. -/
theorem borelSerreVcd_imaginaryQuadratic [IsTotallyComplex K] (hdeg : finrank ℚ K = 2)
    {n : ℕ} (hn : 1 ≤ n) :
    borelSerreVcdSL K n = n * (n - 1) ∧ borelSerreVcdGL K n = n * (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsl : borelSerreVcdSL K (1 + k) = (1 + k) * (1 + k - 1) := by
    rw [borelSerreVcdSL_of_isTotallyComplex K (1 + k), hdeg, Nat.add_sub_cancel_left]
    have hexp : (1 + k) ^ 2 = 1 + (2 * k + k ^ 2) := by ring
    have hmul : (1 + k) * k = k + k ^ 2 := by ring
    omega
  have hgl : borelSerreVcdGL K (1 + k) = (1 + k) * (1 + k - 1) := by
    rw [borelSerreVcdGL_of_isTotallyComplex K (1 + k), hdeg, Nat.add_sub_cancel_left]
    have hexp : (1 + k) ^ 2 = (1 + k) + (1 + k) * k := by ring
    omega
  exact ⟨hsl, hgl⟩

end BorelSerreInvariants

/-! ## 7. Unconditional Arithmetic Base Cases (`n = 1`) via Genuine `groupCohomology` -/

section ArithmeticBaseCases

/-- Canonical multiplicative isomorphism `GL (Fin 1) R ≃* Rˣ` for any ring `R`. -/
def glFinOneMulEquivUnits (R : Type u) [Ring R] :
    Matrix.GeneralLinearGroup (Fin 1) R ≃* Rˣ where
  toFun g :=
    { val := (g : Matrix (Fin 1) (Fin 1) R) 0 0
      inv := (↑g⁻¹ : Matrix (Fin 1) (Fin 1) R) 0 0
      val_inv := by
        simpa [Matrix.mul_apply] using
          congrArg (fun M : Matrix (Fin 1) (Fin 1) R ↦ M 0 0) g.mul_inv
      inv_val := by
        simpa [Matrix.mul_apply] using
          congrArg (fun M : Matrix (Fin 1) (Fin 1) R ↦ M 0 0) g.inv_mul }
  invFun u :=
    { val := Matrix.of fun _ _ ↦ (u : R)
      inv := Matrix.of fun _ _ ↦ (↑u⁻¹ : R)
      val_inv := Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [Matrix.mul_apply]
      inv_val := Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [Matrix.mul_apply] }
  left_inv g := Units.ext (Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl)
  right_inv _ := Units.ext rfl
  map_mul' _ _ := Units.ext (by simp [Matrix.mul_apply])

private local instance instSubsingletonSLFinOne (R : Type u) [CommRing R] :
    Subsingleton (Matrix.SpecialLinearGroup (Fin 1) R) := by
  refine ⟨fun A B ↦ ?_⟩
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hA : A.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using A.2
  have hB : B.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using B.2
  exact hA.trans hB.symm

/-- For every commutative ring `R`, `SL_1(R) = {I_1}` satisfies
`HasIntegralCohomDimLE (SpecialLinearGroup (Fin 1) R) 0`. -/
theorem hasIntegralCohomDimLE_sl_fin_one (R : Type u) [CommRing R] :
    HasIntegralCohomDimLE (Matrix.SpecialLinearGroup (Fin 1) R) 0 :=
  hasIntegralCohomDimLE_zero_of_subsingleton (Matrix.SpecialLinearGroup (Fin 1) R)

/-- Unconditional Borel–Serre theorem for `SL_1(𝓞_K)` over an arbitrary number field `K`:
`virtualCohomDim (SL_1(𝓞_K)) = (borelSerreVcdSL K 1 : ℕ∞) = 0`. -/
theorem virtualCohomDim_sl_fin_one_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    virtualCohomDim (Matrix.SpecialLinearGroup (Fin 1) (𝓞 K)) =
      (borelSerreVcdSL K 1 : ℕ∞) := by
  rw [borelSerreVcdSL_one, Nat.cast_zero, ← le_zero_iff]
  exact virtualCohomDim_le_nat_iff.mpr
    (hasVirtualCohomDimLE_of_hasIntegralCohomDimLE (hasIntegralCohomDimLE_sl_fin_one (𝓞 K)))

private local instance instFiniteIntUnits : Finite ℤˣ :=
  Finite.of_equiv Bool
    { toFun := fun b ↦ if b then 1 else -1
      invFun := fun u ↦ decide (u = 1)
      left_inv := fun b ↦ Bool.casesOn b (by decide) (by decide)
      right_inv := fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · decide
        · decide }

/-- Unconditional virtual cohomological dimension bound for `GL_1(ℤ) ≅ {±1}`:
`HasVirtualCohomDimLE (GL (Fin 1) ℤ) 0`, witnessed by the index-`2` trivial subgroup `{I_1}`. -/
theorem hasVirtualCohomDimLE_gl_fin_one_int :
    HasVirtualCohomDimLE (Matrix.GeneralLinearGroup (Fin 1) ℤ) 0 := by
  have : Finite (Matrix.GeneralLinearGroup (Fin 1) ℤ) :=
    Finite.of_equiv ℤˣ (glFinOneMulEquivUnits ℤ).toEquiv.symm
  exact hasVirtualCohomDimLE_zero_of_finite (Matrix.GeneralLinearGroup (Fin 1) ℤ)

/-- Exact unconditional evaluation `virtualCohomDim (GL (Fin 1) ℤ) = 0 = borelSerreVcdGL ℚ 1`,
contrasting with `¬ HasIntegralCohomDimLE (GL (Fin 1) ℤ) d` due to `{±1}`-torsion. -/
theorem virtualCohomDim_gl_fin_one_int :
    virtualCohomDim (Matrix.GeneralLinearGroup (Fin 1) ℤ) = 0 ∧
      HasRationalCohomDimLE (Matrix.GeneralLinearGroup (Fin 1) ℤ) 0 ∧
      (∀ d : ℕ, ¬ HasIntegralCohomDimLE (Matrix.GeneralLinearGroup (Fin 1) ℤ) d) := by
  have : Finite (Matrix.GeneralLinearGroup (Fin 1) ℤ) :=
    Finite.of_equiv ℤˣ (glFinOneMulEquivUnits ℤ).toEquiv.symm
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have : Nontrivial (Matrix.GeneralLinearGroup (Fin 1) ℤ) :=
    (glFinOneMulEquivUnits ℤ).toEquiv.nontrivial
  exact ⟨virtualCohomDim_eq_zero_of_finite (Matrix.GeneralLinearGroup (Fin 1) ℤ),
    hasRationalCohomDimLE_of_finite (Matrix.GeneralLinearGroup (Fin 1) ℤ),
    not_hasIntegralCohomDimLE_of_finite_nontrivial (Matrix.GeneralLinearGroup (Fin 1) ℤ)⟩

/-- The free fundamental-unit subgroup `U_free(K) ≤ (𝓞 K)ˣ` generated by
`NumberField.Units.fundSystem K`. -/
noncomputable def freeUnitsSubgroup (K : Type u) [Field K] [NumberField K] : Subgroup (𝓞 K)ˣ :=
  Subgroup.closure (Set.range (NumberField.Units.fundSystem K))

/-- Group homomorphism `(Fin (Units.rank K) → Multiplicative ℤ) →* (𝓞 K)ˣ` sending an exponent
tuple `e` to `∏ i, (fundSystem K i) ^ (e i).toAdd`. -/
noncomputable def fundSystemLatticeHom (K : Type u) [Field K] [NumberField K] :
    (Fin (NumberField.Units.rank K) → Multiplicative ℤ) →* (𝓞 K)ˣ where
  toFun e := ∏ i, (NumberField.Units.fundSystem K i) ^ (e i).toAdd
  map_one' := by simp
  map_mul' e₁ e₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (NumberField.Units.fundSystem K i) ^ ((e₁ i).toAdd + (e₂ i).toAdd) = _
    rw [zpow_add]

/-- Injectivity of `fundSystemLatticeHom K` via uniqueness in Dirichlet's unit theorem. -/
theorem fundSystemLatticeHom_injective (K : Type u) [Field K] [NumberField K] :
    Function.Injective (fundSystemLatticeHom K) := by
  intro e₁ e₂ heq
  let p₁ : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ) :=
    ⟨1, fun i ↦ (e₁ i).toAdd⟩
  let p₂ : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → ℤ) :=
    ⟨1, fun i ↦ (e₂ i).toAdd⟩
  have h1 : fundSystemLatticeHom K e₁ =
      (p₁.1 : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (p₁.2 i) := by
    simp [fundSystemLatticeHom, p₁]
  have h2 : fundSystemLatticeHom K e₁ =
      (p₂.1 : (𝓞 K)ˣ) * ∏ i, (NumberField.Units.fundSystem K i) ^ (p₂.2 i) := by
    rw [heq]
    simp [fundSystemLatticeHom, p₂]
  have hp : p₁ = p₂ :=
    (NumberField.Units.exist_unique_eq_mul_prod K (fundSystemLatticeHom K e₁)).unique h1 h2
  ext i
  exact Multiplicative.toAdd.injective (congrFun (congrArg Prod.snd hp) i)

/-- The image of `fundSystemLatticeHom K` equals `freeUnitsSubgroup K`. -/
theorem fundSystemLatticeHom_range_eq (K : Type u) [Field K] [NumberField K] :
    (fundSystemLatticeHom K).range = freeUnitsSubgroup K := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨e, rfl⟩
    change ∏ i, (NumberField.Units.fundSystem K i) ^ (e i).toAdd ∈ freeUnitsSubgroup K
    exact Subgroup.prod_mem (freeUnitsSubgroup K) fun i _ ↦
      Subgroup.zpow_mem (freeUnitsSubgroup K)
        (Subgroup.subset_closure (Set.mem_range_self i)) _
  · rw [freeUnitsSubgroup, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    classical
    refine ⟨Pi.mulSingle i (Multiplicative.ofAdd 1), ?_⟩
    simp only [fundSystemLatticeHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.mulSingle_eq_of_ne hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim

/-- Dirichlet's fundamental-unit subgroup `freeUnitsSubgroup K` is isomorphic to the free abelian
group `Fin (Units.rank K) → Multiplicative ℤ`. -/
noncomputable def freeUnitsSubgroupMulEquiv (K : Type u) [Field K] [NumberField K] :
    (Fin (NumberField.Units.rank K) → Multiplicative ℤ) ≃* freeUnitsSubgroup K :=
  (MonoidHom.ofInjective (fundSystemLatticeHom_injective K)).trans
    (MulEquiv.subgroupCongr (fundSystemLatticeHom_range_eq K))

/-- Dirichlet's fundamental-unit subgroup `freeUnitsSubgroup K` has finite index in `(𝓞 K)ˣ`. -/
theorem finiteIndex_freeUnitsSubgroup (K : Type u) [Field K] [NumberField K] :
    (freeUnitsSubgroup K).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  refine Finite.of_surjective
    (fun ζ : NumberField.Units.torsion K ↦
      (QuotientGroup.mk (ζ : (𝓞 K)ˣ) : (𝓞 K)ˣ ⧸ freeUnitsSubgroup K)) fun q ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨⟨ζ, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨ζ, QuotientGroup.eq.mpr ?_⟩
  rw [hu, inv_mul_cancel_left, ← fundSystemLatticeHom_range_eq]
  exact ⟨fun i ↦ Multiplicative.ofAdd (e i), rfl⟩

/-- Unconditional Borel–Serre base case for `GL_1(𝓞_K)` over any number field `K : Type` of unit
rank `Units.rank K ≤ 1` (covering `ℚ`, imaginary quadratic, real quadratic, and complex cubic
fields): `virtualCohomDim (GL_1(𝓞_K)) = (borelSerreVcdGL K 1 : ℕ∞)`. -/
theorem virtualCohomDim_gl_fin_one_ringOfIntegers_of_rank_le_one (K : Type) [Field K]
    [NumberField K] (hr : NumberField.Units.rank K ≤ 1) :
    virtualCohomDim (Matrix.GeneralLinearGroup (Fin 1) (𝓞 K)) =
      (borelSerreVcdGL K 1 : ℕ∞) := by
  rw [borelSerreVcdGL_one, virtualCohomDim_eq_of_mulEquiv (glFinOneMulEquivUnits (𝓞 K))]
  have : (freeUnitsSubgroup K).FiniteIndex := finiteIndex_freeUnitsSubgroup K
  rw [← virtualCohomDim_eq_of_finiteIndex (freeUnitsSubgroup K),
    ← virtualCohomDim_eq_of_mulEquiv (freeUnitsSubgroupMulEquiv K)]
  interval_cases hrank : NumberField.Units.rank K
  · have : Subsingleton (Fin 0 → Multiplicative ℤ) := inferInstance
    simp
  · rw [virtualCohomDim_eq_of_mulEquiv (MulEquiv.piUnique (fun _ : Fin 1 ↦ Multiplicative ℤ))]
    exact integralCohomDim_multiplicative_int.2.2

/-- Unconditional lower bound for unit rank `r ≥ 1`: rational transfer along the diagonal
fundamental unit forces `1 ≤ virtualCohomDim (GL_1(𝓞_K))`. -/
theorem one_le_virtualCohomDim_gl_fin_one_ringOfIntegers (K : Type) [Field K] [NumberField K]
    (hr : 1 ≤ NumberField.Units.rank K) :
    (1 : ℕ∞) ≤ virtualCohomDim (Matrix.GeneralLinearGroup (Fin 1) (𝓞 K)) := by
  by_contra hlt
  have hle0 : virtualCohomDim (Matrix.GeneralLinearGroup (Fin 1) (𝓞 K)) ≤ (0 : ℕ) := by
    rw [Nat.cast_zero]
    exact Order.le_of_lt_add_one (not_le.mp hlt)
  have hvcdUnits : HasVirtualCohomDimLE (𝓞 K)ˣ 0 :=
    (hasVirtualCohomDimLE_iff_of_mulEquiv (glFinOneMulEquivUnits (𝓞 K))).mp
      (virtualCohomDim_le_nat_iff.mp hle0)
  let ιZ : Multiplicative ℤ →* (Fin (NumberField.Units.rank K) → Multiplicative ℤ) :=
    { toFun := fun z _ ↦ z
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hιZ_inj : Function.Injective ιZ := fun x y hxy ↦ congrFun hxy ⟨0, hr⟩
  have hcomp : Function.Injective ((fundSystemLatticeHom K).comp ιZ) :=
    (fundSystemLatticeHom_injective K).comp hιZ_inj
  exact not_hasVirtualCohomDimLE_zero_multiplicative_int
    (hasVirtualCohomDimLE_of_injective hcomp hvcdUnits)

end ArithmeticBaseCases

end PaperLib.Algebra.KTheory.VirtualCohomDim
