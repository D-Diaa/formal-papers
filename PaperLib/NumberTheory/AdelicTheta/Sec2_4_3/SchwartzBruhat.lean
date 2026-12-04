module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Sequences
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import PaperLib.Analysis.LocallyConvex.Nuclear
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The `S`-Local Schwartz–Bruhat Space as a Strict Montel LF-Space

This module constructs the canonical `S`-local Schwartz–Bruhat space
$\mathcal{S}(\mathbb{A}_{K, S})$ (`NumberField.AdelicTheta.Sec243.SLocalSchwartz K S`) for a
number field `K` and a finite set `S` of finite places of `K`, equips it with its strict LF
locally convex topology as the countable inductive limit of the Fréchet–Montel level spaces
`SLocalSchwartzLevel K S n`, establishes strict LF regularity and the Montel (Heine–Borel)
property, and constructs the continuous Euler / radial derivative operator `sLocalEulerDeriv`.

## Main declarations

- **Finite `S`-adic balls, open compact subgroups, and finite quotients**:
  `sLocalCompactBall`, `sLocalCompactSubgroup`, `isCompact_sLocalCompactBall`,
  `isOpen_sLocalCompactSubgroup`, `sLocalCompactSubgroup_le_ball`, `sLocalCompactBall_mono`,
  `sLocalCompactSubgroup_antitone`, `SLocalFinQuot`, `instFiniteSLocalFinQuot`.
- **The `S`-local Schwartz–Bruhat space and level subspaces**:
  `SLocalSchwartz`, `SLocalSchwartz.evalAt`, `SLocalSchwartzLevel`, `sLocalSchwartzLevelEquiv`,
  `sLocalLevelEmbed`, `instUniformSpaceSLocalSchwartz`, `sLocalSchwartzLevelCLE`, `sLocalProj`,
  `topologicalSpace_eq_finalLocallyConvexTopology_level`.
- **Strict LF regularity, Montel compactness, and sequential continuity**:
  `isCompact_closure_of_isVonNBounded_level`, `isVonNBounded_iff_exists_level`,
  `isCompact_closure_of_isVonNBounded`, `continuous_of_seqContinuous`.
- **Euler / radial derivative operator**:
  `radialDerivCLM`, `radialDerivCLM_apply`, `eulerDerivArchCLM`, `eulerDerivArchCLM_apply`,
  `hasDerivAt_rpow_eval_arch`, `sLocalEulerDeriv`, `sLocalEulerDeriv_apply`,
  `sLocalEulerDeriv_mem_level`.
- **Non-vacuity**:
  `gaussianSLocalSchwartz`, `gaussianSLocalSchwartz_mem_level_zero`,
  `gaussianSLocalSchwartz_ne_zero`.

## Source correspondence

- Standard theory of `S`-local Schwartz–Bruhat spaces on $\mathbb{A}_{K, S}$ as strict countable
  inductive limits of nuclear Fréchet–Montel spaces and the archimedean Euler operator
  $1 + d^{-1} \sum_i x_i \partial_i$ intertwining radial scaling $t \mapsto t f(t^{1/d} x)$.
-/

@[expose] public section

noncomputable section

open Filter Function IsDedekindDomain NumberField NumberField.mixedEmbedding Set Topology
open scoped BoundedContinuousFunction NNReal SchwartzMap

namespace NumberField.AdelicTheta.Sec243

attribute [local instance] Classical.propDecidable

section SLocalBallsAndQuotients

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The `n`-th compact open ball in the finite `S`-adic factor `∏_{v ∈ S} K_v`, cut out by
`Valued.v (y v) ≤ exp n` at every `v ∈ S`. -/
def sLocalCompactBall (n : ℕ) : Set (∀ v : S, v.1.adicCompletion K) :=
  {y | ∀ v : S, Valued.v (y v) ≤ WithZero.exp (n : ℤ)}

/-- The `n`-th open compact additive subgroup in `∏_{v ∈ S} K_v`, cut out by
`Valued.v (y v) ≤ exp (-n)` at every `v ∈ S`. -/
def sLocalCompactSubgroup (n : ℕ) : AddSubgroup (∀ v : S, v.1.adicCompletion K) where
  carrier := {y | ∀ v : S, Valued.v (y v) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' v := by simp
  add_mem' {x y} hx hy v := (Valued.v.map_add _ _).trans (max_le (hx v) (hy v))
  neg_mem' {x} hx v := by simpa using hx v

variable {K S}

@[simp]
theorem mem_sLocalCompactBall {n : ℕ} {y : ∀ v : S, v.1.adicCompletion K} :
    y ∈ sLocalCompactBall K S n ↔ ∀ v : S, Valued.v (y v) ≤ WithZero.exp (n : ℤ) :=
  Iff.rfl

@[simp]
theorem mem_sLocalCompactSubgroup {n : ℕ} {y : ∀ v : S, v.1.adicCompletion K} :
    y ∈ sLocalCompactSubgroup K S n ↔ ∀ v : S, Valued.v (y v) ≤ WithZero.exp (-(n : ℤ)) :=
  Iff.rfl

variable (K S)

/-- Zero lies in every `sLocalCompactBall K S n`. -/
theorem zero_mem_sLocalCompactBall (n : ℕ) : (0 : ∀ v : S, v.1.adicCompletion K) ∈
    sLocalCompactBall K S n := fun _ ↦ by simp

/-- The `n`-th compact ball is closed under addition (ultrametric property). -/
theorem add_mem_sLocalCompactBall {n : ℕ} {x y : ∀ v : S, v.1.adicCompletion K}
    (hx : x ∈ sLocalCompactBall K S n) (hy : y ∈ sLocalCompactBall K S n) :
    x + y ∈ sLocalCompactBall K S n := fun v ↦
  (Valued.v.map_add _ _).trans (max_le (hx v) (hy v))

/-- The `n`-th compact open subgroup is contained in the `n`-th compact open ball. -/
theorem sLocalCompactSubgroup_le_ball (n : ℕ) :
    (sLocalCompactSubgroup K S n : Set (∀ v : S, v.1.adicCompletion K)) ⊆
      sLocalCompactBall K S n := fun _ hy v ↦
  (hy v).trans (WithZero.exp_le_exp.mpr (by omega))

/-- Translating by an element of `sLocalCompactSubgroup K S n` preserves membership in
`sLocalCompactBall K S n`. -/
theorem add_mem_sLocalCompactBall_iff {n : ℕ} {y h : ∀ v : S, v.1.adicCompletion K}
    (hh : h ∈ sLocalCompactSubgroup K S n) :
    y + h ∈ sLocalCompactBall K S n ↔ y ∈ sLocalCompactBall K S n :=
  ⟨fun hyh ↦ by
    have hneg : -h ∈ sLocalCompactBall K S n :=
      sLocalCompactSubgroup_le_ball K S n ((sLocalCompactSubgroup K S n).neg_mem hh)
    simpa [add_assoc] using add_mem_sLocalCompactBall K S hyh hneg,
   fun hy ↦ add_mem_sLocalCompactBall K S hy (sLocalCompactSubgroup_le_ball K S n hh)⟩

/-- The compact balls `sLocalCompactBall K S n` are monotone in `n`. -/
theorem sLocalCompactBall_mono : Monotone (sLocalCompactBall K S) := fun _ _ hmn _ hy v ↦
  (hy v).trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr hmn))

/-- The compact open subgroups `sLocalCompactSubgroup K S n` are antitone in `n`. -/
theorem sLocalCompactSubgroup_antitone : Antitone (sLocalCompactSubgroup K S) :=
  fun _ _ hmn _ hy v ↦ (hy v).trans (WithZero.exp_le_exp.mpr (by omega))

/-- Every `sLocalCompactBall K S n` is compact in `∏_{v ∈ S} K_v`. -/
theorem isCompact_sLocalCompactBall (n : ℕ) : IsCompact (sLocalCompactBall K S n) := by
  rw [show sLocalCompactBall K S n =
      Set.univ.pi fun v : S ↦ {x : v.1.adicCompletion K | Valued.v x ≤ WithZero.exp (n : ℤ)} by
    ext y; simp]
  refine isCompact_univ_pi fun v ↦ ?_
  let _ : Finite (𝓞 K ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
  obtain ⟨z, hz⟩ := v.1.valuedAdicCompletion_surjective K (WithZero.exp (n : ℤ))
  rw [show {x : v.1.adicCompletion K | Valued.v x ≤ WithZero.exp (n : ℤ)} =
      {x : v.1.adicCompletion K |
        ValuativeRel.valuation (v.1.adicCompletion K) x ≤
          ValuativeRel.valuation (v.1.adicCompletion K) z} by
    ext x; simp only [Set.mem_ofPred_eq, ← hz]
    exact (Valuation.vle_iff_le
      (Valued.v : Valuation (v.1.adicCompletion K) (WithZero (Multiplicative ℤ)))).symm.trans
      (Valuation.vle_iff_le (ValuativeRel.valuation (v.1.adicCompletion K)))]
  exact IsNonarchimedeanLocalField.isCompact_closedBall (v.1.adicCompletion K)
    (ValuativeRel.valuation (v.1.adicCompletion K) z)

/-- Every `sLocalCompactSubgroup K S n` is open in `∏_{v ∈ S} K_v`. -/
theorem isOpen_sLocalCompactSubgroup (n : ℕ) :
    IsOpen (sLocalCompactSubgroup K S n : Set (∀ v : S, v.1.adicCompletion K)) := by
  rw [show (sLocalCompactSubgroup K S n : Set (∀ v : S, v.1.adicCompletion K)) =
      Set.univ.pi fun v : S ↦
        {x : v.1.adicCompletion K | Valued.v x ≤ WithZero.exp (-(n : ℤ))} by
    ext y; simp]
  exact isOpen_set_pi Set.finite_univ fun v _ ↦
    v.1.isOpen_setOf_valued_le (K := K) WithZero.exp_ne_zero

/-- The finite set of cosets of `sLocalCompactSubgroup K S n` meeting `sLocalCompactBall K S n`. -/
abbrev SLocalFinQuot (n : ℕ) : Type _ :=
  ↥((QuotientAddGroup.mk : (∀ v : S, v.1.adicCompletion K) →
      (∀ v : S, v.1.adicCompletion K) ⧸ sLocalCompactSubgroup K S n) ''
    sLocalCompactBall K S n)

private theorem discreteTopology_quotient_sLocalCompactSubgroup (n : ℕ) :
    DiscreteTopology ((∀ v : S, v.1.adicCompletion K) ⧸ sLocalCompactSubgroup K S n) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  rw [show ({0} : Set ((∀ v : S, v.1.adicCompletion K) ⧸ sLocalCompactSubgroup K S n)) =
      (QuotientAddGroup.mk : (∀ v : S, v.1.adicCompletion K) →
        (∀ v : S, v.1.adicCompletion K) ⧸ sLocalCompactSubgroup K S n) ''
        (sLocalCompactSubgroup K S n : Set (∀ v : S, v.1.adicCompletion K)) by
    ext q; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun hq ↦ hq ▸ ⟨0, (sLocalCompactSubgroup K S n).zero_mem, rfl⟩,
      fun ⟨y, hy, hyq⟩ ↦ hyq ▸ (QuotientAddGroup.eq_zero_iff y).mpr hy⟩]
  exact QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ (isOpen_sLocalCompactSubgroup K S n)

/-- The coset space `SLocalFinQuot K S n` is finite for every level `n`. -/
instance instFiniteSLocalFinQuot (n : ℕ) : Finite (SLocalFinQuot K S n) := by
  let _ := discreteTopology_quotient_sLocalCompactSubgroup K S n
  have hcomp : IsCompact ((QuotientAddGroup.mk : (∀ v : S, v.1.adicCompletion K) →
      (∀ v : S, v.1.adicCompletion K) ⧸ sLocalCompactSubgroup K S n) ''
      sLocalCompactBall K S n) :=
    (isCompact_sLocalCompactBall K S n).image QuotientAddGroup.continuous_mk
  exact hcomp.finite_of_discrete.to_subtype

/-- A chosen representative in `sLocalCompactBall K S n` for each coset
`q : SLocalFinQuot K S n`. -/
def sLocalFinQuotRep (n : ℕ) (q : SLocalFinQuot K S n) :
    ∀ v : S, v.1.adicCompletion K :=
  q.2.choose

theorem sLocalFinQuotRep_mem (n : ℕ) (q : SLocalFinQuot K S n) :
    sLocalFinQuotRep K S n q ∈ sLocalCompactBall K S n :=
  q.2.choose_spec.1

theorem mk_sLocalFinQuotRep (n : ℕ) (q : SLocalFinQuot K S n) :
    (QuotientAddGroup.mk (sLocalFinQuotRep K S n q) :
      (∀ v : S, v.1.adicCompletion K) ⧸ sLocalCompactSubgroup K S n) = q.1 :=
  q.2.choose_spec.2

end SLocalBallsAndQuotients

/-! ### The `S`-local Schwartz–Bruhat space `SLocalSchwartz K S` and level subspaces -/

section SLocalSchwartzSpace

/-- The canonical `S`-local Schwartz–Bruhat space `𝒮(𝔸_{K, S})`, consisting of locally constant,
compactly supported functions on `∏_{v ∈ S} K_v` taking values in the archimedean Schwartz space
`𝓢(mixedSpace K, ℂ)`. -/
@[ext]
structure SLocalSchwartz (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) where
  /-- The underlying map from the finite `S`-adic factor to archimedean Schwartz functions. -/
  toFun : (∀ v : S, v.1.adicCompletion K) → 𝓢(mixedSpace K, ℂ)
  /-- Existence of a level `n` controlling both compact support and open-subgroup invariance. -/
  exists_level : ∃ n : ℕ,
    (∀ y, y ∉ sLocalCompactBall K S n → toFun y = 0) ∧
    (∀ y h, h ∈ sLocalCompactSubgroup K S n → toFun (y + h) = toFun y)

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

namespace SLocalSchwartz

/-- Pointwise evaluation of an `S`-local Schwartz–Bruhat function at an archimedean coordinate
`x : mixedSpace K` and finite `S`-adic coordinate `y : ∏_{v ∈ S} K_v`. -/
def evalAt (f : SLocalSchwartz K S) (x : mixedSpace K)
    (y : ∀ v : S, v.1.adicCompletion K) : ℂ :=
  f.toFun y x

@[simp]
theorem evalAt_apply (f : SLocalSchwartz K S) (x : mixedSpace K)
    (y : ∀ v : S, v.1.adicCompletion K) :
    f.evalAt x y = f.toFun y x := rfl

private theorem exists_level_binary {f g : SLocalSchwartz K S}
    {op : 𝓢(mixedSpace K, ℂ) → 𝓢(mixedSpace K, ℂ) → 𝓢(mixedSpace K, ℂ)} (hop0 : op 0 0 = 0) :
    ∃ n : ℕ, (∀ y, y ∉ sLocalCompactBall K S n → op (f.toFun y) (g.toFun y) = 0) ∧
      (∀ y h, h ∈ sLocalCompactSubgroup K S n →
        op (f.toFun (y + h)) (g.toFun (y + h)) = op (f.toFun y) (g.toFun y)) := by
  obtain ⟨n₁, hs₁, hi₁⟩ := f.exists_level
  obtain ⟨n₂, hs₂, hi₂⟩ := g.exists_level
  refine ⟨max n₁ n₂, fun y hy ↦ ?_, fun y h hh ↦ ?_⟩
  · rw [hs₁ y fun h ↦ hy (sLocalCompactBall_mono K S (le_max_left n₁ n₂) h),
      hs₂ y fun h ↦ hy (sLocalCompactBall_mono K S (le_max_right n₁ n₂) h), hop0]
  · rw [hi₁ y h (sLocalCompactSubgroup_antitone K S (le_max_left n₁ n₂) hh),
      hi₂ y h (sLocalCompactSubgroup_antitone K S (le_max_right n₁ n₂) hh)]

/-- Zero element of `SLocalSchwartz K S`. -/
instance instZero : Zero (SLocalSchwartz K S) :=
  ⟨⟨0, ⟨0, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩⟩

/-- Pointwise addition on `SLocalSchwartz K S`. -/
instance instAdd : Add (SLocalSchwartz K S) :=
  ⟨fun f g ↦ ⟨fun y ↦ f.toFun y + g.toFun y, by exact exists_level_binary (add_zero 0)⟩⟩

/-- Pointwise negation on `SLocalSchwartz K S`. -/
instance instNeg : Neg (SLocalSchwartz K S) :=
  ⟨fun f ↦ ⟨fun y ↦ -f.toFun y, by
    obtain ⟨n, hs, hi⟩ := f.exists_level
    exact ⟨n, fun y hy ↦ by simp [hs y hy], fun y h hh ↦ by simp [hi y h hh]⟩⟩⟩

/-- Pointwise subtraction on `SLocalSchwartz K S`. -/
instance instSub : Sub (SLocalSchwartz K S) :=
  ⟨fun f g ↦ ⟨fun y ↦ f.toFun y - g.toFun y, by exact exists_level_binary (sub_self 0)⟩⟩

/-- Pointwise `ℂ`-scalar multiplication on `SLocalSchwartz K S`. -/
instance instSMulComplex : SMul ℂ (SLocalSchwartz K S) :=
  ⟨fun c f ↦ ⟨fun y ↦ c • f.toFun y, by
    obtain ⟨n, hs, hi⟩ := f.exists_level
    exact ⟨n, fun y hy ↦ by simp [hs y hy], fun y h hh ↦ by simp [hi y h hh]⟩⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on `SLocalSchwartz K S`. -/
instance instSMulReal : SMul ℝ (SLocalSchwartz K S) :=
  ⟨fun r f ↦ ⟨fun y ↦ r • f.toFun y, by
    obtain ⟨n, hs, hi⟩ := f.exists_level
    exact ⟨n, fun y hy ↦ by simp [hs y hy], fun y h hh ↦ by simp [hi y h hh]⟩⟩⟩

@[simp]
theorem zero_apply (y : ∀ v : S, v.1.adicCompletion K) :
    (0 : SLocalSchwartz K S).toFun y = 0 := rfl

@[simp]
theorem add_apply (f g : SLocalSchwartz K S) (y : ∀ v : S, v.1.adicCompletion K) :
    (f + g).toFun y = f.toFun y + g.toFun y := rfl

@[simp]
theorem neg_apply (f : SLocalSchwartz K S) (y : ∀ v : S, v.1.adicCompletion K) :
    (-f).toFun y = -f.toFun y := rfl

@[simp]
theorem sub_apply (f g : SLocalSchwartz K S) (y : ∀ v : S, v.1.adicCompletion K) :
    (f - g).toFun y = f.toFun y - g.toFun y := rfl

@[simp]
theorem smul_apply (c : ℂ) (f : SLocalSchwartz K S) (y : ∀ v : S, v.1.adicCompletion K) :
    (c • f).toFun y = c • f.toFun y := rfl

@[simp]
theorem real_smul_apply (r : ℝ) (f : SLocalSchwartz K S) (y : ∀ v : S, v.1.adicCompletion K) :
    (r • f).toFun y = r • f.toFun y := rfl

/-- Additive commutative group structure on `SLocalSchwartz K S`. -/
instance instAddCommGroup : AddCommGroup (SLocalSchwartz K S) where
  add_assoc f g h := by ext y x; exact add_assoc (f.toFun y x) (g.toFun y x) (h.toFun y x)
  zero_add f := by ext y x; exact zero_add (f.toFun y x)
  add_zero f := by ext y x; exact add_zero (f.toFun y x)
  add_comm f g := by ext y x; exact add_comm (f.toFun y x) (g.toFun y x)
  neg_add_cancel f := by ext y x; exact neg_add_cancel (f.toFun y x)
  sub_eq_add_neg f g := by ext y x; exact sub_eq_add_neg (f.toFun y x) (g.toFun y x)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `ℂ`-vector space structure on `SLocalSchwartz K S`. -/
instance instModuleComplex : Module ℂ (SLocalSchwartz K S) where
  one_smul f := by ext y x; exact one_smul ℂ (f.toFun y x)
  mul_smul c₁ c₂ f := by ext y x; exact mul_smul c₁ c₂ (f.toFun y x)
  smul_zero c := by ext y x; exact smul_zero c
  smul_add c f g := by ext y x; exact smul_add c (f.toFun y x) (g.toFun y x)
  add_smul c₁ c₂ f := by ext y x; exact add_smul c₁ c₂ (f.toFun y x)
  zero_smul f := by ext y x; exact zero_smul ℂ (f.toFun y x)

/-- `ℝ`-vector space structure on `SLocalSchwartz K S`. -/
instance instModuleReal : Module ℝ (SLocalSchwartz K S) where
  one_smul f := by ext y x; exact one_smul ℝ (f.toFun y x)
  mul_smul r₁ r₂ f := by ext y x; exact mul_smul r₁ r₂ (f.toFun y x)
  smul_zero r := by ext y x; exact smul_zero r
  smul_add r f g := by ext y x; exact smul_add r (f.toFun y x) (g.toFun y x)
  add_smul r₁ r₂ f := by ext y x; exact add_smul r₁ r₂ (f.toFun y x)
  zero_smul f := by ext y x; exact zero_smul ℝ (f.toFun y x)

/-- Scalar tower compatibility `ℝ → ℂ → SLocalSchwartz K S`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (SLocalSchwartz K S) where
  smul_assoc r c f := by ext y x; exact smul_assoc r c (f.toFun y x)

end SLocalSchwartz

end SLocalSchwartzSpace

section SLocalLevelsAndLF

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The `n`-th level submodule `SLocalSchwartzLevel K S n ≤ SLocalSchwartz K S`, consisting of
elements supported in `sLocalCompactBall K S n` and invariant under
`sLocalCompactSubgroup K S n`. -/
def SLocalSchwartzLevel (n : ℕ) : Submodule ℂ (SLocalSchwartz K S) where
  carrier := {f |
    (∀ y, y ∉ sLocalCompactBall K S n → f.toFun y = 0) ∧
    (∀ y h, h ∈ sLocalCompactSubgroup K S n → f.toFun (y + h) = f.toFun y)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun y hy ↦ by simp [hf.1 y hy, hg.1 y hy],
     fun y h hh ↦ by simp [hf.2 y h hh, hg.2 y h hh]⟩
  smul_mem' c {f} hf :=
    ⟨fun y hy ↦ by simp [hf.1 y hy],
     fun y h hh ↦ by simp [hf.2 y h hh]⟩

variable {K S}

@[simp]
theorem mem_sLocalSchwartzLevel_iff {n : ℕ} {f : SLocalSchwartz K S} :
    f ∈ SLocalSchwartzLevel K S n ↔
      (∀ y, y ∉ sLocalCompactBall K S n → f.toFun y = 0) ∧
      (∀ y h, h ∈ sLocalCompactSubgroup K S n → f.toFun (y + h) = f.toFun y) :=
  Iff.rfl

variable (K S)

/-- The level filtration `SLocalSchwartzLevel K S` is monotone in `n`. -/
theorem sLocalSchwartzLevel_mono : Monotone (SLocalSchwartzLevel K S) := by
  intro m n hmn f hf
  refine ⟨fun y hy ↦ hf.1 y fun h ↦ hy (sLocalCompactBall_mono K S hmn h),
    fun y h hh ↦ hf.2 y h (sLocalCompactSubgroup_antitone K S hmn hh)⟩

private theorem quotLift_level_props (n : ℕ) (g : SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) :
    (∀ y, y ∉ sLocalCompactBall K S n →
      (if hy : y ∈ sLocalCompactBall K S n then
        g ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩ else 0) = 0) ∧
    (∀ y h, h ∈ sLocalCompactSubgroup K S n →
      (if hyh : y + h ∈ sLocalCompactBall K S n then
        g ⟨QuotientAddGroup.mk (y + h), ⟨y + h, hyh, rfl⟩⟩ else 0) =
      (if hy : y ∈ sLocalCompactBall K S n then
        g ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩ else 0)) := by
  refine ⟨fun y hy ↦ dite_eq_right_iff.mpr fun h ↦ (hy h).elim, fun y h hh ↦ ?_⟩
  have hiff := add_mem_sLocalCompactBall_iff K S hh (y := y)
  by_cases hy : y ∈ sLocalCompactBall K S n
  · have hyh : y + h ∈ sLocalCompactBall K S n := hiff.mpr hy
    rw [dite_eq_left_of_eq_true (eq_true hyh), dite_eq_left_of_eq_true (eq_true hy)]
    congr 1; apply Subtype.ext
    change QuotientAddGroup.mk (y + h) = QuotientAddGroup.mk y
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff h).mpr hh, add_zero]
  · have hyh : y + h ∉ sLocalCompactBall K S n := fun h' ↦ hy (hiff.mp h')
    rw [dite_eq_right_of_eq_false (eq_false hyh), dite_eq_right_of_eq_false (eq_false hy)]

/-- Algebraic identification of the `n`-th level subspace with the finite product of archimedean
Schwartz spaces indexed by `SLocalFinQuot K S n`. -/
def sLocalSchwartzLevelEquiv (n : ℕ) :
    SLocalSchwartzLevel K S n ≃ₗ[ℂ] (SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) where
  toFun f q := f.1.toFun (sLocalFinQuotRep K S n q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨{ toFun := fun y ↦
         if hy : y ∈ sLocalCompactBall K S n then
           g ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩
         else 0
       exists_level := by exact ⟨n, quotLift_level_props K S n g⟩ },
     by exact quotLift_level_props K S n g⟩
  left_inv f := by
    apply Subtype.ext; ext y x
    change (if hy : y ∈ sLocalCompactBall K S n then
      f.1.toFun (sLocalFinQuotRep K S n ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩) else 0) x =
      f.1.toFun y x
    by_cases hy : y ∈ sLocalCompactBall K S n
    · rw [dite_eq_left_of_eq_true (eq_true hy)]
      let q : SLocalFinQuot K S n := ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩
      have hdiff : -y + sLocalFinQuotRep K S n q ∈ sLocalCompactSubgroup K S n :=
        QuotientAddGroup.eq.mp (mk_sLocalFinQuotRep K S n q).symm
      rw [show sLocalFinQuotRep K S n q = y + (-y + sLocalFinQuotRep K S n q) by abel,
        f.2.2 y _ hdiff]
    · rw [dite_eq_right_of_eq_false (eq_false hy), f.2.1 y hy]
  right_inv g := by
    funext q
    change (if hy : sLocalFinQuotRep K S n q ∈ sLocalCompactBall K S n then
      g ⟨QuotientAddGroup.mk (sLocalFinQuotRep K S n q),
        ⟨sLocalFinQuotRep K S n q, hy, rfl⟩⟩ else 0) = g q
    rw [dite_eq_left_of_eq_true (eq_true (sLocalFinQuotRep_mem K S n q))]
    exact congrArg g (Subtype.ext (mk_sLocalFinQuotRep K S n q))

/-- The canonical `ℂ`-linear embedding of the `n`-th finite product of archimedean Schwartz spaces
into `SLocalSchwartz K S`. -/
def sLocalLevelEmbed (n : ℕ) :
    (SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) →ₗ[ℂ] SLocalSchwartz K S :=
  (SLocalSchwartzLevel K S n).subtype.comp (sLocalSchwartzLevelEquiv K S n).symm.toLinearMap

theorem sLocalLevelEmbed_apply_toFun (n : ℕ)
    (g : SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) (y : ∀ v : S, v.1.adicCompletion K) :
    (sLocalLevelEmbed K S n g).toFun y =
      if hy : y ∈ sLocalCompactBall K S n then
        g ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩
      else 0 := rfl

/-! ### Strict LF locally convex topology and uniformity on `SLocalSchwartz K S` -/

/-- The canonical uniform structure on `SLocalSchwartz K S`, whose induced topology is
definitionally the strict LF locally convex final topology generated by `sLocalLevelEmbed K S n`. -/
instance instUniformSpaceSLocalSchwartz : UniformSpace (SLocalSchwartz K S) :=
  let _ : TopologicalSpace (SLocalSchwartz K S) :=
    TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ
  IsTopologicalAddGroup.rightUniformSpace (SLocalSchwartz K S)

/-- Definitional identification of the topology on `SLocalSchwartz K S` with the final locally
convex topology generated by `sLocalLevelEmbed K S n`. -/
theorem topologicalSpace_sLocalSchwartz_eq :
    (instUniformSpaceSLocalSchwartz K S).toTopologicalSpace =
      TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ :=
  rfl

/-- `SLocalSchwartz K S` is a topological additive group. -/
instance instIsTopologicalAddGroupSLocalSchwartz : IsTopologicalAddGroup (SLocalSchwartz K S) :=
  let _ : TopologicalSpace (SLocalSchwartz K S) :=
    TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ
  inferInstance

/-- `SLocalSchwartz K S` is a uniform additive group. -/
instance instIsUniformAddGroupSLocalSchwartz : IsUniformAddGroup (SLocalSchwartz K S) :=
  isUniformAddGroup_of_addCommGroup

/-- Real scalar multiplication on `SLocalSchwartz K S` is jointly continuous. -/
instance instContinuousSMulRealSLocalSchwartz : ContinuousSMul ℝ (SLocalSchwartz K S) :=
  let _ : TopologicalSpace (SLocalSchwartz K S) :=
    TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ
  inferInstance

/-- `SLocalSchwartz K S` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceRealSLocalSchwartz : LocallyConvexSpace ℝ (SLocalSchwartz K S) :=
  let _ : TopologicalSpace (SLocalSchwartz K S) :=
    TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ
  inferInstance

/-- Complex scalar multiplication on `SLocalSchwartz K S` is jointly continuous. -/
instance instContinuousSMulComplexSLocalSchwartz : ContinuousSMul ℂ (SLocalSchwartz K S) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (sLocalLevelEmbed K S)

/-- Each level embedding `sLocalLevelEmbed K S n` is continuous. -/
theorem continuous_sLocalLevelEmbed (n : ℕ) : Continuous (sLocalLevelEmbed K S n) :=
  TauCeti.FinalLocallyConvexTopology.continuous
    (fun m : ℕ ↦ (sLocalLevelEmbed K S m).restrictScalars ℝ) n

/-- Pointwise evaluation at a finite `S`-adic coordinate `y` is a continuous `ℂ`-linear map
into `𝓢(mixedSpace K, ℂ)`. -/
def sLocalEvalFiniteCLM (y : ∀ v : S, v.1.adicCompletion K) :
    SLocalSchwartz K S →L[ℂ] 𝓢(mixedSpace K, ℂ) where
  toFun f := f.toFun y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    change @Continuous (SLocalSchwartz K S) 𝓢(mixedSpace K, ℂ)
      (TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ)
      inferInstance (LinearMap.mk ⟨fun f : SLocalSchwartz K S ↦ f.toFun y, fun _ _ ↦ rfl⟩
        fun _ _ ↦ rfl : SLocalSchwartz K S →ₗ[ℂ] 𝓢(mixedSpace K, ℂ))
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro n
    change Continuous fun g : SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ) ↦
      (sLocalLevelEmbed K S n g).toFun y
    by_cases hy : y ∈ sLocalCompactBall K S n
    · rw [show (fun g : SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ) ↦
            (sLocalLevelEmbed K S n g).toFun y) =
          fun g ↦ g ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩ from
        funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hy)]
      exact continuous_apply _
    · rw [show (fun g : SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ) ↦
            (sLocalLevelEmbed K S n g).toFun y) = fun _ ↦ 0 from
        funext fun _ ↦ dite_eq_right_of_eq_false (eq_false hy)]
      exact continuous_const

@[simp]
theorem sLocalEvalFiniteCLM_apply (y : ∀ v : S, v.1.adicCompletion K) (f : SLocalSchwartz K S) :
    sLocalEvalFiniteCLM K S y f = f.toFun y := rfl

/-- Joint pointwise evaluation `(x, y) ↦ f.toFun y x` as a continuous `ℂ`-linear functional on
`SLocalSchwartz K S`. -/
def sLocalEvalAtCLM (x : mixedSpace K) (y : ∀ v : S, v.1.adicCompletion K) :
    SLocalSchwartz K S →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ (mixedSpace K) ℂ).comp
      (sLocalEvalFiniteCLM K S y))

@[simp]
theorem sLocalEvalAtCLM_apply (x : mixedSpace K) (y : ∀ v : S, v.1.adicCompletion K)
    (f : SLocalSchwartz K S) :
    sLocalEvalAtCLM K S x y f = f.toFun y x := rfl

/-- `SLocalSchwartz K S` is Hausdorff because continuous point evaluations separate points. -/
instance instT2SpaceSLocalSchwartz : T2Space (SLocalSchwartz K S) := by
  let Φ : SLocalSchwartz K S → ((∀ v : S, v.1.adicCompletion K) × mixedSpace K → ℂ) :=
    fun f p ↦ sLocalEvalAtCLM K S p.2 p.1 f
  refine T2Space.of_injective_continuous (f := Φ) ?_
    (continuous_pi fun p ↦ (sLocalEvalAtCLM K S p.2 p.1).continuous)
  intro f g hfg; ext y x; exact congrFun hfg (y, x)

/-- Continuous linear map projecting `SLocalSchwartz K S` onto the `n`-th coset product by
sampling at the chosen coset representatives `sLocalFinQuotRep K S n`. -/
def sLocalProjToQuot (n : ℕ) :
    SLocalSchwartz K S →L[ℂ] (SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) where
  toFun f q := f.toFun (sLocalFinQuotRep K S n q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun q ↦ (sLocalEvalFiniteCLM K S (sLocalFinQuotRep K S n q)).continuous

/-- Topological linear isomorphism identifying the `n`-th level subspace `SLocalSchwartzLevel K S n`
(carrying the subspace topology from `SLocalSchwartz K S`) with the finite product of archimedean
Schwartz spaces `SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)`. -/
def sLocalSchwartzLevelCLE (n : ℕ) :
    SLocalSchwartzLevel K S n ≃L[ℂ] (SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) where
  toLinearEquiv := sLocalSchwartzLevelEquiv K S n
  continuous_toFun := (sLocalProjToQuot K S n).continuous.comp continuous_subtype_val
  continuous_invFun := continuous_induced_rng.mpr (continuous_sLocalLevelEmbed K S n)

@[simp]
theorem sLocalSchwartzLevelCLE_apply (n : ℕ) (f : SLocalSchwartzLevel K S n)
    (q : SLocalFinQuot K S n) :
    sLocalSchwartzLevelCLE K S n f q = f.1.toFun (sLocalFinQuotRep K S n q) := rfl

/-- Continuous `ℂ`-linear retraction of `SLocalSchwartz K S` onto the `n`-th level subspace
`SLocalSchwartzLevel K S n`. -/
def sLocalProj (n : ℕ) : SLocalSchwartz K S →L[ℂ] SLocalSchwartzLevel K S n :=
  (sLocalSchwartzLevelCLE K S n).symm.toContinuousLinearMap.comp (sLocalProjToQuot K S n)

/-- `sLocalProj K S n` acts as the identity on `SLocalSchwartzLevel K S n`. -/
theorem sLocalProj_apply_of_mem (n : ℕ) (f : SLocalSchwartzLevel K S n) :
    sLocalProj K S n f.1 = f :=
  (sLocalSchwartzLevelCLE K S n).symm_apply_apply f

/-- Explicit formula for `sLocalProj K S n` at a finite `S`-adic point `y`. -/
theorem sLocalProj_apply_toFun (n : ℕ) (f : SLocalSchwartz K S)
    (y : ∀ v : S, v.1.adicCompletion K) :
    (sLocalProj K S n f).1.toFun y =
      if hy : y ∈ sLocalCompactBall K S n then
        f.toFun (sLocalFinQuotRep K S n ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩)
      else 0 := rfl

/-- The strict LF topology on `SLocalSchwartz K S` agrees with the final locally convex topology
generated by the level subspace inclusions `(SLocalSchwartzLevel K S n).subtype`. -/
theorem topologicalSpace_eq_finalLocallyConvexTopology_level :
    (instUniformSpaceSLocalSchwartz K S).toTopologicalSpace =
      TauCeti.finalLocallyConvexTopology
        (fun n : ℕ ↦ (SLocalSchwartzLevel K S n).subtype.restrictScalars ℝ) := by
  let fL : ∀ n : ℕ, SLocalSchwartzLevel K S n →ₗ[ℝ] SLocalSchwartz K S :=
    fun n ↦ (SLocalSchwartzLevel K S n).subtype.restrictScalars ℝ
  let fE : ∀ n : ℕ, (SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) →ₗ[ℝ] SLocalSchwartz K S :=
    fun n ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ
  change TauCeti.finalLocallyConvexTopology fE = TauCeti.finalLocallyConvexTopology fL
  apply le_antisymm
  · refine (TauCeti.FinalLocallyConvexTopology.le_iff fE
      (TauCeti.finalLocallyConvexTopology fL)).mpr fun n ↦
      @Continuous.comp _ (SLocalSchwartzLevel K S n) (SLocalSchwartz K S)
        inferInstance inferInstance (TauCeti.finalLocallyConvexTopology fL)
        (sLocalSchwartzLevelCLE K S n).symm (fL n)
        (TauCeti.FinalLocallyConvexTopology.continuous fL n)
        (sLocalSchwartzLevelCLE K S n).symm.continuous
  · exact (TauCeti.FinalLocallyConvexTopology.le_iff fL
      (TauCeti.finalLocallyConvexTopology fE)).mpr fun _ ↦ continuous_subtype_val

/-- Every level subspace `SLocalSchwartzLevel K S n` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceRealLevel (n : ℕ) :
    LocallyConvexSpace ℝ (SLocalSchwartzLevel K S n) :=
  LocallyConvexSpace.induced ((SLocalSchwartzLevel K S n).subtype.restrictScalars ℝ)

/-- Every level subspace `SLocalSchwartzLevel K S n` is first-countable (metrizable Fréchet). -/
instance instFirstCountableTopologyLevel (n : ℕ) :
    FirstCountableTopology (SLocalSchwartzLevel K S n) :=
  (sLocalSchwartzLevelCLE K S n).toHomeomorph.isInducing.firstCountableTopology

/-- Every level subspace `SLocalSchwartzLevel K S n` is complete. -/
instance instCompleteSpaceLevel (n : ℕ) : CompleteSpace (SLocalSchwartzLevel K S n) := by
  have _ : IsUniformAddGroup (SLocalSchwartzLevel K S n) :=
    IsUniformAddGroup.comap (SLocalSchwartzLevel K S n).subtype.toAddMonoidHom
  let e : SLocalSchwartzLevel K S n ≃ᵤ (SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) :=
    { toEquiv := (sLocalSchwartzLevelCLE K S n).toEquiv
      uniformContinuous_toFun :=
        uniformContinuous_of_continuousAt_zero (sLocalSchwartzLevelCLE K S n).toAddMonoidHom
          (sLocalSchwartzLevelCLE K S n).continuous.continuousAt
      uniformContinuous_invFun :=
        uniformContinuous_of_continuousAt_zero (sLocalSchwartzLevelCLE K S n).symm.toAddMonoidHom
          (sLocalSchwartzLevelCLE K S n).symm.continuous.continuousAt }
  exact e.completeSpace_iff.mpr inferInstance

/-! ### Montel property on each level and strict LF regularity on `SLocalSchwartz K S` -/

private def mixedSpaceToEuclideanCLE :
    mixedSpace K ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℚ K)) :=
  (euclidean.toMixed K).symm.trans
    ((stdOrthonormalBasis ℝ (euclidean.mixedSpace K)).reindex
      (finCongr (euclidean.finrank K))).repr.toContinuousLinearEquiv

private def schwartzMixedSpaceEquivEuclidean :
    𝓢(mixedSpace K, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ K)), ℂ) where
  toLinearEquiv :=
    { toFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedSpaceToEuclideanCLE K).symm
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedSpaceToEuclideanCLE K)
      left_inv f := by ext x; simp
      right_inv g := by ext x; simp }
  continuous_toFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedSpaceToEuclideanCLE K).symm).continuous
  continuous_invFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedSpaceToEuclideanCLE K)).continuous

private theorem isCompact_closure_of_isVonNBounded_mixedSpace
    {B : Set 𝓢(mixedSpace K, ℂ)} (hB : Bornology.IsVonNBounded ℂ B) :
    IsCompact (closure B) := by
  let e := schwartzMixedSpaceEquivEuclidean K
  let _ : IsSchwartzSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ K)), ℂ) :=
    SchwartzMap.isSchwartzSpace (Module.finrank ℚ K)
  let _ : PolynormableSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℚ K)), ℂ) :=
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (Module.finrank ℚ K))) ℂ).toPolynormableSpace
  have hcomp' : IsCompact (closure (e '' B)) :=
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded isClosed_closure
      (hB.image e.toContinuousLinearMap).closure
  have himg : e.symm '' closure (e '' B) = closure B := by
    rw [e.symm.image_closure, Set.image_image]; simp [Set.image_id']
  rw [← himg]; exact hcomp'.image e.symm.continuous

variable {K S}

/-- **Montel property on each level `n`**: the closure of every von Neumann bounded subset of
`SLocalSchwartzLevel K S n` is compact. -/
theorem isCompact_closure_of_isVonNBounded_level {n : ℕ}
    {B : Set (SLocalSchwartzLevel K S n)} (hB : Bornology.IsVonNBounded ℂ B) :
    IsCompact (closure B) := by
  let e := sLocalSchwartzLevelCLE K S n
  have hB' : Bornology.IsVonNBounded ℂ (e '' B) := hB.image e.toContinuousLinearMap
  let Kprod : Set (SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ)) :=
    Set.univ.pi fun q ↦
      closure ((fun g : SLocalFinQuot K S n → 𝓢(mixedSpace K, ℂ) ↦ g q) '' (e '' B))
  have hKcomp : IsCompact Kprod := isCompact_univ_pi fun q ↦
    isCompact_closure_of_isVonNBounded_mixedSpace K
      (hB'.image (ContinuousLinearMap.proj (R := ℂ) q))
  have hcomp' : IsCompact (closure (e '' B)) :=
    hKcomp.of_isClosed_subset isClosed_closure
      (closure_minimal (fun g hg q _ ↦ subset_closure ⟨g, hg, rfl⟩)
        (isClosed_set_pi fun _ _ ↦ isClosed_closure))
  have himg : e.symm '' closure (e '' B) = closure B := by
    rw [e.symm.image_closure, Set.image_image]; simp [Set.image_id']
  rw [← himg]; exact hcomp'.image e.symm.continuous

/-- **Strict LF regularity of `SLocalSchwartz K S`**: a subset `B` is von Neumann bounded in
`SLocalSchwartz K S` if and only if it is contained in, and von Neumann bounded in, some finite
level subspace `SLocalSchwartzLevel K S n`. -/
theorem isVonNBounded_iff_exists_level {B : Set (SLocalSchwartz K S)} :
    Bornology.IsVonNBounded ℂ B ↔
      ∃ n : ℕ, ∃ B₀ : Set (SLocalSchwartzLevel K S n),
        Bornology.IsVonNBounded ℂ B₀ ∧ B ⊆ (SLocalSchwartzLevel K S n).subtype '' B₀ := by
  constructor
  · intro hB
    have hexists_level : ∃ N : ℕ, B ⊆ (SLocalSchwartzLevel K S N : Set (SLocalSchwartz K S)) := by
      by_contra hnot; push Not at hnot
      have hstep : ∀ k : ℕ, ∃ f ∈ B, ∃ y : ∀ v : S, v.1.adicCompletion K, ∃ x : mixedSpace K,
          (f - (sLocalProj K S k f).1).toFun y x ≠ 0 := by
        intro k
        obtain ⟨f, hfB, hfnot⟩ := Set.not_subset.mp (hnot k)
        have hne : f - (sLocalProj K S k f).1 ≠ 0 := fun h0 ↦
          hfnot ((sub_eq_zero.mp h0) ▸ (sLocalProj K S k f).2)
        have hpt : ∃ y x, (f - (sLocalProj K S k f).1).toFun y x ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (by ext y x; exact hall y x)
        obtain ⟨y, x, hyx⟩ := hpt; exact ⟨f, hfB, y, x, hyx⟩
      choose f hfB y x hfx using hstep
      let φ : ℕ → SLocalSchwartz K S →L[ℂ] ℂ := fun k ↦
        (sLocalEvalAtCLM K S (x k) (y k)).comp
          (ContinuousLinearMap.id ℂ (SLocalSchwartz K S) -
            (SLocalSchwartzLevel K S k).subtypeL.comp (sLocalProj K S k))
      have hφ_ne : ∀ k : ℕ, φ k (f k) ≠ 0 := hfx
      have hφ_vanish : ∀ (N k : ℕ), N ≤ k → ∀ g : SLocalSchwartz K S,
          g ∈ SLocalSchwartzLevel K S N → φ k g = 0 := by
        intro N k hNk g hgN
        have hproj : (sLocalProj K S k g).1 = g := by
          simpa using congrArg Subtype.val
            (sLocalProj_apply_of_mem K S k ⟨g, sLocalSchwartzLevel_mono K S hNk hgN⟩)
        change (g - (sLocalProj K S k g).1).toFun (y k) (x k) = 0; simp [hproj]
      let w : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ‖φ k (f k)‖
      have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦
        div_pos (by positivity) (norm_pos_iff.mpr (hφ_ne k))
      have htsum_eq : ∀ (N : ℕ) (g : SLocalSchwartz K S), g ∈ SLocalSchwartzLevel K S N →
          (∑' k : ℕ, w k * ‖φ k g‖) = ∑ k ∈ Finset.range N, w k * ‖φ k g‖ := fun N g hgN ↦
        tsum_eq_sum fun k hk ↦ by
          simp [hφ_vanish N k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)) g hgN]
      let p : Seminorm ℂ (SLocalSchwartz K S) :=
        { toFun := fun g ↦ ∑' k : ℕ, w k * ‖φ k g‖
          map_zero' := by simp
          add_le' := fun g₁ g₂ ↦ by
            obtain ⟨N₁, hN₁⟩ := g₁.exists_level; obtain ⟨N₂, hN₂⟩ := g₂.exists_level
            let N := max N₁ N₂
            have hg₁ := sLocalSchwartzLevel_mono K S (le_max_left N₁ N₂) hN₁
            have hg₂ := sLocalSchwartzLevel_mono K S (le_max_right N₁ N₂) hN₂
            rw [htsum_eq N (g₁ + g₂) ((SLocalSchwartzLevel K S N).add_mem hg₁ hg₂),
              htsum_eq N g₁ hg₁, htsum_eq N g₂ hg₂, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [map_add, ← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw_pos k).le
          neg' := fun g ↦ by simp only [map_neg, norm_neg]
          smul' := fun c g ↦ by
            obtain ⟨N, hN⟩ := g.exists_level
            rw [htsum_eq N (c • g) ((SLocalSchwartzLevel K S N).smul_mem c hN),
              htsum_eq N g hN, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, _root_.norm_smul]; ring }
      have hp_cont : Continuous p := by
        change @Continuous (SLocalSchwartz K S) ℝ
          (TauCeti.finalLocallyConvexTopology
            fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ) inferInstance p
        rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff (sLocalLevelEmbed K S) p]
        intro N
        rw [show (p.comp (sLocalLevelEmbed K S N) : _ → ℝ) =
            fun g ↦ ∑ k ∈ Finset.range N, w k * ‖φ k (sLocalLevelEmbed K S N g)‖ from
          funext fun g ↦ htsum_eq N _ ((sLocalSchwartzLevelEquiv K S N).symm g).2]
        exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul
          (continuous_norm.comp ((φ k).continuous.comp (continuous_sLocalLevelEmbed K S N)))
      obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hB (Seminorm.ball_mem_nhds hp_cont one_pos))
      let c : ℂ := ((max r 0 + 1 : ℝ) : ℂ)
      have hc_norm : ‖c‖ = max r 0 + 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hB_le : ∀ g ∈ B, p g ≤ max r 0 + 1 := fun g hg ↦ by
        obtain ⟨u, hu, hcu⟩ := hr c (by rw [hc_norm]; linarith [le_max_left r 0]) hg
        rw [Seminorm.mem_ball_zero] at hu
        rw [← hcu, map_smul_eq_mul, hc_norm]
        exact mul_le_of_le_one_right (by positivity) hu.le
      obtain ⟨k, hk⟩ := exists_nat_gt (max r 0 + 1)
      obtain ⟨N, hN⟩ := (f k).exists_level
      have hkN : k < N := by
        by_contra hle; exact hφ_ne k (hφ_vanish N k (Nat.le_of_not_lt hle) (f k) hN)
      have hpk_ge : (k : ℝ) + 1 ≤ p (f k) := by
        change (k : ℝ) + 1 ≤ ∑' j : ℕ, w j * ‖φ j (f k)‖
        rw [htsum_eq N (f k) hN,
          ← div_mul_cancel₀ ((k : ℝ) + 1) (norm_ne_zero_iff.mpr (hφ_ne k))]
        exact Finset.single_le_sum (f := fun j ↦ w j * ‖φ j (f k)‖)
          (fun j _ ↦ mul_nonneg (hw_pos j).le (norm_nonneg _)) (Finset.mem_range.mpr hkN)
      linarith [hB_le (f k) (hfB k)]
    obtain ⟨N, hBN⟩ := hexists_level
    refine ⟨N, sLocalProj K S N '' B, hB.image (sLocalProj K S N), fun g hgB ↦
      ⟨sLocalProj K S N g, ⟨g, hgB, rfl⟩, ?_⟩⟩
    simpa using congrArg Subtype.val (sLocalProj_apply_of_mem K S N ⟨g, hBN hgB⟩)
  · rintro ⟨n, B₀, hB₀, hsub⟩
    exact (hB₀.image (SLocalSchwartzLevel K S n).subtypeL).subset hsub

/-- **Montel / Heine–Borel property of `SLocalSchwartz K S`**: the closure of every von Neumann
bounded subset of `SLocalSchwartz K S` is compact. -/
theorem isCompact_closure_of_isVonNBounded {B : Set (SLocalSchwartz K S)}
    (hB : Bornology.IsVonNBounded ℂ B) : IsCompact (closure B) := by
  obtain ⟨n, B₀, hB₀, hsub⟩ := isVonNBounded_iff_exists_level.mp hB
  have hcomp₀ : IsCompact (closure B₀) := isCompact_closure_of_isVonNBounded_level hB₀
  have hcomp : IsCompact ((SLocalSchwartzLevel K S n).subtype '' closure B₀) :=
    hcomp₀.image continuous_subtype_val
  have hsub' : B ⊆ (SLocalSchwartzLevel K S n).subtype '' closure B₀ :=
    hsub.trans (Set.image_mono subset_closure)
  exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub' hcomp.isClosed)

/-- Every sequentially continuous `ℂ`-linear map out of `SLocalSchwartz K S` into a locally convex
vector space is continuous. -/
theorem continuous_of_seqContinuous {G : Type*} [AddCommGroup G] [Module ℝ G] [Module ℂ G]
    [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    [LocallyConvexSpace ℝ G] (T : SLocalSchwartz K S →ₗ[ℂ] G) (hT : SeqContinuous T) :
    Continuous T := by
  change @Continuous (SLocalSchwartz K S) G
    (TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ)
    inferInstance T
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
  intro n
  have hseq : SeqContinuous (T ∘ (sLocalLevelEmbed K S n).restrictScalars ℝ) :=
    fun u g hu ↦ hT ((continuous_sLocalLevelEmbed K S n).seqContinuous hu)
  exact hseq.continuous

end SLocalLevelsAndLF

/-! ### Euler / radial derivative operator on `𝓢(mixedSpace K, ℂ)` and `SLocalSchwartz K S` -/

section EulerDerivative

variable (K : Type*) [Field K] [NumberField K]

/-- The radial Euler vector field `∑ i, x_i ∂_i` on the archimedean Schwartz space
`𝓢(mixedSpace K, ℂ)`, expressed as a continuous `ℂ`-linear endomorphism. -/
def radialDerivCLM : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  let b := Module.finBasis ℝ (mixedSpace K)
  ∑ i, (SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace K ↦ (b.repr x i : ℂ))).comp
    ((SchwartzMap.evalCLM ℂ (mixedSpace K) ℂ (b i)).comp
      (SchwartzMap.fderivCLM ℂ (mixedSpace K) ℂ))

/-- Pointwise formula for `radialDerivCLM K`: independent of the basis choice,
`(radialDerivCLM K f) x = fderiv ℝ f x x`. -/
theorem radialDerivCLM_apply (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    radialDerivCLM K f x = fderiv ℝ f x x := by
  let b := Module.finBasis ℝ (mixedSpace K)
  have htemp (i) : Function.HasTemperateGrowth (fun z : mixedSpace K ↦ (b.repr z i : ℂ)) :=
    (Complex.ofRealCLM.comp
      ((Finsupp.lapply i).comp b.repr.toLinearMap).toContinuousLinearMap).hasTemperateGrowth
  simp only [radialDerivCLM, ContinuousLinearMap.comp_apply, sum_apply]
  trans ∑ i, (b.repr x i : ℝ) • fderiv ℝ f x (b i)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply (htemp i), SchwartzMap.evalCLM_apply_apply,
      SchwartzMap.fderivCLM_apply, smul_eq_mul, Complex.real_smul]
  · simp_rw [← map_smul]; rw [← map_sum, b.sum_repr x]

/-- The archimedean Euler derivative operator `id + (finrank ℚ K)⁻¹ • radialDerivCLM K` on
`𝓢(mixedSpace K, ℂ)`. -/
def eulerDerivArchCLM : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  ContinuousLinearMap.id ℂ _ + ((Module.finrank ℚ K : ℂ)⁻¹) • radialDerivCLM K

/-- Pointwise formula for `eulerDerivArchCLM K`. -/
theorem eulerDerivArchCLM_apply (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    eulerDerivArchCLM K f x = f x + ((Module.finrank ℚ K : ℝ)⁻¹ : ℝ) • fderiv ℝ f x x := by
  simp only [eulerDerivArchCLM, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    radialDerivCLM_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- Key radial derivative identity: for `t > 0`,
`d/dt [t * f (t^(1/d) • x)] = (eulerDerivArchCLM K f) (t^(1/d) • x)` where `d = [K : ℚ]`. -/
theorem hasDerivAt_rpow_eval_arch (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) • x))
      (eulerDerivArchCLM K f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • x)) t := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  have hsmul : HasDerivAt (fun s : ℝ ↦ (s ^ d⁻¹) • x) ((d⁻¹ * t ^ (d⁻¹ - 1)) • x) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).smul_const x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f ((s ^ d⁻¹) • x))
      (fderiv ℝ f ((t ^ d⁻¹) • x) ((d⁻¹ * t ^ (d⁻¹ - 1)) • x)) t :=
    f.differentiableAt.hasFDerivAt.comp_hasDerivAt t hsmul
  refine (h1.mul hcomp).congr_deriv ?_
  rw [eulerDerivArchCLM_apply, one_mul]; congr 1
  have hpow : t * (d⁻¹ * t ^ (d⁻¹ - 1)) = d⁻¹ * t ^ d⁻¹ := by
    calc t * (d⁻¹ * t ^ (d⁻¹ - 1)) = d⁻¹ * (t ^ (1 : ℝ) * t ^ (d⁻¹ - 1)) := by
          rw [Real.rpow_one]; ring
      _ = d⁻¹ * t ^ (1 + (d⁻¹ - 1)) := by rw [← Real.rpow_add ht]
      _ = d⁻¹ * t ^ d⁻¹ := by ring_nf
  calc (t : ℂ) * fderiv ℝ f ((t ^ d⁻¹) • x) ((d⁻¹ * t ^ (d⁻¹ - 1)) • x)
      = fderiv ℝ f ((t ^ d⁻¹) • x) (t • ((d⁻¹ * t ^ (d⁻¹ - 1)) • x)) := by
        rw [← Complex.real_smul, ← map_smul]
    _ = d⁻¹ • fderiv ℝ f ((t ^ d⁻¹) • x) ((t ^ d⁻¹) • x) := by
        rw [smul_smul, hpow, mul_smul, map_smul]

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Underlying `ℂ`-linear endomorphism of `sLocalEulerDeriv K S`. -/
def sLocalEulerDerivLM : SLocalSchwartz K S →ₗ[ℂ] SLocalSchwartz K S where
  toFun f :=
    { toFun := fun y ↦ eulerDerivArchCLM K (f.toFun y)
      exists_level := by
        obtain ⟨n, hs, hi⟩ := f.exists_level
        exact ⟨n, fun y hy ↦ by simp [hs y hy], fun y h hh ↦ by simp [hi y h hh]⟩ }
  map_add' f g := by
    ext y x
    change eulerDerivArchCLM K (f.toFun y + g.toFun y) x =
      (eulerDerivArchCLM K (f.toFun y) + eulerDerivArchCLM K (g.toFun y)) x
    rw [map_add]
  map_smul' c f := by
    ext y x
    change eulerDerivArchCLM K (c • f.toFun y) x = (c • eulerDerivArchCLM K (f.toFun y)) x
    rw [map_smul]

/-- The continuous Euler / radial derivative operator on `SLocalSchwartz K S`, acting
coordinatewise on the archimedean component by `eulerDerivArchCLM K`. -/
def sLocalEulerDeriv : SLocalSchwartz K S →L[ℂ] SLocalSchwartz K S where
  toLinearMap := sLocalEulerDerivLM K S
  cont := by
    change @Continuous (SLocalSchwartz K S) (SLocalSchwartz K S)
      (TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ)
      inferInstance (sLocalEulerDerivLM K S)
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro n
    rw [show (sLocalEulerDerivLM K S : SLocalSchwartz K S → SLocalSchwartz K S) ∘
        (sLocalLevelEmbed K S n).restrictScalars ℝ =
        fun g ↦ sLocalLevelEmbed K S n (fun q ↦ eulerDerivArchCLM K (g q)) by
      funext g; ext y x
      change eulerDerivArchCLM K ((sLocalLevelEmbed K S n g).toFun y) x =
        (sLocalLevelEmbed K S n (fun q ↦ eulerDerivArchCLM K (g q))).toFun y x
      rw [sLocalLevelEmbed_apply_toFun, sLocalLevelEmbed_apply_toFun]; split_ifs <;> simp]
    exact (continuous_sLocalLevelEmbed K S n).comp
      (continuous_pi fun q ↦ (eulerDerivArchCLM K).continuous.comp (continuous_apply q))

@[simp]
theorem sLocalEulerDeriv_apply (f : SLocalSchwartz K S) (y : ∀ v : S, v.1.adicCompletion K) :
    (sLocalEulerDeriv K S f).toFun y = eulerDerivArchCLM K (f.toFun y) := rfl

variable {K S}

/-- `sLocalEulerDeriv K S` preserves every level subspace `SLocalSchwartzLevel K S n`. -/
theorem sLocalEulerDeriv_mem_level {f : SLocalSchwartz K S} {n : ℕ}
    (hf : f ∈ SLocalSchwartzLevel K S n) :
    sLocalEulerDeriv K S f ∈ SLocalSchwartzLevel K S n :=
  ⟨fun y hy ↦ by simp [hf.1 y hy], fun y h hh ↦ by simp [hf.2 y h hh]⟩

end EulerDerivative

/-! ### Non-vacuity witness -/

section NonVacuity

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

private theorem gaussianIndicator_level_zero :
    (∀ y, y ∉ sLocalCompactBall K S 0 →
      (if y ∈ sLocalCompactSubgroup K S 0 then
        TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one) else 0) = 0) ∧
    (∀ y h, h ∈ sLocalCompactSubgroup K S 0 →
      (if y + h ∈ sLocalCompactSubgroup K S 0 then
        TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one) else 0) =
      (if y ∈ sLocalCompactSubgroup K S 0 then
        TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one) else 0)) := by
  refine ⟨fun y hy ↦ ite_eq_right_iff.mpr fun h ↦
      (hy (sLocalCompactSubgroup_le_ball K S 0 h)).elim, fun y h hh ↦ ?_⟩
  have hiff : y + h ∈ sLocalCompactSubgroup K S 0 ↔ y ∈ sLocalCompactSubgroup K S 0 :=
    ⟨fun hyh ↦ by simpa using (sLocalCompactSubgroup K S 0).sub_mem hyh hh,
     fun hy ↦ (sLocalCompactSubgroup K S 0).add_mem hy hh⟩
  simp only [hiff]

/-- Concrete nonzero element of `SLocalSchwartz K S`: the standard archimedean Gaussian at
parameter `1` tensored with the indicator function of `sLocalCompactSubgroup K S 0`. -/
def gaussianSLocalSchwartz : SLocalSchwartz K S where
  toFun y :=
    if y ∈ sLocalCompactSubgroup K S 0 then
      TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)
    else 0
  exists_level := by exact ⟨0, gaussianIndicator_level_zero K S⟩

/-- `gaussianSLocalSchwartz K S` lies in the level-`0` subspace `SLocalSchwartzLevel K S 0`. -/
theorem gaussianSLocalSchwartz_mem_level_zero :
    gaussianSLocalSchwartz K S ∈ SLocalSchwartzLevel K S 0 :=
  gaussianIndicator_level_zero K S

/-- Non-vacuity witness: `gaussianSLocalSchwartz K S` is nonzero (its value at `(0, 0)` is `1`). -/
theorem gaussianSLocalSchwartz_ne_zero : gaussianSLocalSchwartz K S ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun f : SLocalSchwartz K S ↦ f.toFun 0 0) h
  simp [gaussianSLocalSchwartz] at h0

end NonVacuity

end NumberField.AdelicTheta.Sec243
