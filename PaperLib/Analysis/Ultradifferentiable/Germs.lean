/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.Division
public import PaperLib.Analysis.Ultradifferentiable.Quasianalytic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Rings of Denjoy–Carleman Function Germs, Formal Taylor Jets, and Closed Ideals

This module constructs the local ℝ-algebra `DenjoyCarlemanGerm M d` (`A_{M, d} = C^M_0(ℝ^d)`)
of Denjoy–Carleman function germs at the origin in `ℝ^d`, its formal Taylor series homomorphism
into `MvPowerSeries (Fin d) ℝ` (`B_d = ℝ⟦x_1, …, x_d⟧`), and the theory of `𝔪`-adically closed
ideals and sequential Denjoy–Carleman (Silva) convergence.

## Main declarations

* `Ultradifferentiable.denjoyCarlemanGermSubring`, `Ultradifferentiable.DenjoyCarlemanGerm`:
  subring of `Filter.Germ (𝓝 (0 : Fin d → ℝ)) ℝ` consisting of germs represented by functions
  `IsDenjoyCarlemanAt M 0 f`, together with its `CommRing`, `Algebra ℝ`, and `Nontrivial`
  structures, coordinate germs `coordGerm`, and polynomial embedding `mvPolynomialToGerm`.
* `Ultradifferentiable.evalZero`, `Ultradifferentiable.evalDeriv`,
  `Ultradifferentiable.instIsLocalRing`:
  evaluation and partial-derivative functionals at `0`, unit characterization
  `IsUnit u ↔ evalZero u ≠ 0`, local ring structure, `maximalIdeal = RingHom.ker evalZero`, and
  coordinate generation `maximalIdeal = Ideal.span (Set.range coordGerm)` under `IsDiffStable M`.
* `Ultradifferentiable.formalTaylorHom`, `Ultradifferentiable.formalTaylorAlgHom`:
  formal Taylor homomorphism `A_{M, d} →+* ℝ⟦x_1, …, x_d⟧`, quasianalytic injectivity and
  `IsDomain` consequence, exact jet filtration comparison
  `u ∈ 𝔪 ^ k ↔ formalTaylorHom u ∈ 𝔫 ^ k` (`eq:algebra-jets`), and `⨅ k, 𝔪 ^ k = ⊥`.
* `Ultradifferentiable.IsClosedIdeal`, `Ultradifferentiable.IsDenjoyCarlemanSeqTendsto`:
  `𝔪`-adically closed ideals `⨅ k, (I ⊔ 𝔪 ^ k) = I`, equivalence with formal-extension contraction
  `Ideal.comap formalTaylorHom (Ideal.map formalTaylorHom I) = I` (`rem:ClosedIdealsDef`),
  automatic closedness in Noetherian local germ rings, and sequential closedness under weighted
  Denjoy–Carleman norm convergence (`rem:Silva`).

## Source correspondence

* `def:QDC`, `rem:QDCbasic-properties`: `denjoyCarlemanGermSubring`, `DenjoyCarlemanGerm`,
  `instIsLocalRing`, `maximalIdeal_eq_ker_evalZero`, `formalTaylorHom_injective`.
* `eq:algebra-jets`: `mem_pow_maximalIdeal_iff_formalTaylorHom`, `iInf_pow_maximalIdeal_eq_bot`.
* `def:closedideal`, `rem:ClosedIdealsDef`, `rem:Silva`: `IsClosedIdeal`,
  `isClosedIdeal_iff_comap_map`, `IsClosedIdeal.of_isNoetherianRing`,
  `IsDenjoyCarlemanSeqTendsto`, `IsClosedIdeal.mem_of_isDenjoyCarlemanSeqTendsto`.
-/

open Filter Finset Function Metric Set Topology
open scoped ContDiff

namespace Ultradifferentiable

@[expose] public section

/-! ### Local germ ring `A_{M, d} = C^M_0(ℝ^d)` and ℝ-algebra structure -/

section GermRing

/-- The subring of function germs at `0 ∈ ℝ^d` represented by Denjoy–Carleman functions
`IsDenjoyCarlemanAt M 0 f`. -/
def denjoyCarlemanGermSubring (M : ℕ → ℝ) (d : ℕ) [Fact (IsWeightSeq M)] :
    Subring (Germ (𝓝 (0 : Fin d → ℝ)) ℝ) where
  carrier := {u | ∃ f : (Fin d → ℝ) → ℝ,
    IsDenjoyCarlemanAt M 0 f ∧ (f : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = u}
  zero_mem' := ⟨0, (isDenjoyCarlemanOn_zero Fact.out).isDenjoyCarlemanAt isOpen_univ
    (Set.mem_univ 0), rfl⟩
  one_mem' := ⟨1, (isDenjoyCarlemanOn_one Fact.out).isDenjoyCarlemanAt isOpen_univ
    (Set.mem_univ 0), rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, ⟨Uf, hUf_nhds, hUf_open, hf⟩, rfl⟩ ⟨g, ⟨Ug, hUg_nhds, hUg_open, hg⟩, rfl⟩
    exact ⟨f + g, ((hf.mono inter_subset_left).add Fact.out (hUf_open.inter hUg_open)
      (hg.mono inter_subset_right)).isDenjoyCarlemanAt (hUf_open.inter hUg_open)
      ⟨mem_of_mem_nhds hUf_nhds, mem_of_mem_nhds hUg_nhds⟩, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, ⟨Uf, hUf_nhds, hUf_open, hf⟩, rfl⟩ ⟨g, ⟨Ug, hUg_nhds, hUg_open, hg⟩, rfl⟩
    exact ⟨f * g, ((hf.mono inter_subset_left).mul Fact.out (hUf_open.inter hUg_open)
      (hg.mono inter_subset_right)).isDenjoyCarlemanAt (hUf_open.inter hUg_open)
      ⟨mem_of_mem_nhds hUf_nhds, mem_of_mem_nhds hUg_nhds⟩, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, ⟨Uf, hUf_nhds, hUf_open, hf⟩, rfl⟩
    exact ⟨-f, hf.neg.isDenjoyCarlemanAt hUf_open (mem_of_mem_nhds hUf_nhds), rfl⟩

/-- The ring `A_{M, d} = C^M_0(ℝ^d)` of Denjoy–Carleman function germs at `0 ∈ ℝ^d`. -/
def DenjoyCarlemanGerm (M : ℕ → ℝ) (d : ℕ) [Fact (IsWeightSeq M)] : Type :=
  denjoyCarlemanGermSubring M d

instance instCommRingDenjoyCarlemanGerm (M : ℕ → ℝ) (d : ℕ) [Fact (IsWeightSeq M)] :
    CommRing (DenjoyCarlemanGerm M d) :=
  (denjoyCarlemanGermSubring M d).toCommRing

instance instInhabitedDenjoyCarlemanGerm (M : ℕ → ℝ) (d : ℕ) [Fact (IsWeightSeq M)] :
    Inhabited (DenjoyCarlemanGerm M d) := ⟨0⟩

instance instCoeOutDenjoyCarlemanGerm (M : ℕ → ℝ) (d : ℕ) [Fact (IsWeightSeq M)] :
    CoeOut (DenjoyCarlemanGerm M d) (Germ (𝓝 (0 : Fin d → ℝ)) ℝ) :=
  ⟨Subtype.val⟩

variable {M : ℕ → ℝ} {d : ℕ} [Fact (IsWeightSeq M)]

theorem mem_denjoyCarlemanGermSubring_iff {u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ} :
    u ∈ denjoyCarlemanGermSubring M d ↔
      ∃ f : (Fin d → ℝ) → ℝ, IsDenjoyCarlemanAt M 0 f ∧ (f : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = u :=
  Iff.rfl

@[simp, grind =]
theorem coe_mem_denjoyCarlemanGermSubring_iff {f : (Fin d → ℝ) → ℝ} :
    (f : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) ∈ denjoyCarlemanGermSubring M d ↔
      IsDenjoyCarlemanAt M 0 f :=
  ⟨fun ⟨_, hg, hgf⟩ ↦ hg.congr_of_eventuallyEq (Germ.coe_eq.mp hgf), fun hf ↦ ⟨f, hf, rfl⟩⟩

@[ext]
theorem DenjoyCarlemanGerm.ext {u v : DenjoyCarlemanGerm M d}
    (h : (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = (v : Germ (𝓝 (0 : Fin d → ℝ)) ℝ)) : u = v :=
  Subtype.ext h

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_zero :
    ((0 : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = 0 := rfl

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_one :
    ((1 : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = 1 := rfl

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_add (u v : DenjoyCarlemanGerm M d) :
    ((u + v : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
      (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) + (v : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) := rfl

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_neg (u : DenjoyCarlemanGerm M d) :
    ((-u : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
      -(u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) := rfl

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_sub (u v : DenjoyCarlemanGerm M d) :
    ((u - v : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
      (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) - (v : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) := rfl

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_mul (u v : DenjoyCarlemanGerm M d) :
    ((u * v : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
      (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) * (v : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) := rfl

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_pow (u : DenjoyCarlemanGerm M d) (k : ℕ) :
    ((u ^ k : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
      (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) ^ k :=
  (denjoyCarlemanGermSubring M d).coe_pow u k

/-- Construct a `DenjoyCarlemanGerm M d` from a function satisfying `IsDenjoyCarlemanAt M 0 f`. -/
def ofIsDenjoyCarlemanAt (f : (Fin d → ℝ) → ℝ) (hf : IsDenjoyCarlemanAt M 0 f) :
    DenjoyCarlemanGerm M d :=
  ⟨f, coe_mem_denjoyCarlemanGermSubring_iff.mpr hf⟩

@[simp]
theorem coe_ofIsDenjoyCarlemanAt (f : (Fin d → ℝ) → ℝ) (hf : IsDenjoyCarlemanAt M 0 f) :
    ((ofIsDenjoyCarlemanAt f hf : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = f :=
  rfl

@[simp]
theorem ofIsDenjoyCarlemanAt_eq_iff {f g : (Fin d → ℝ) → ℝ}
    {hf : IsDenjoyCarlemanAt M 0 f} {hg : IsDenjoyCarlemanAt M 0 g} :
    ofIsDenjoyCarlemanAt f hf = ofIsDenjoyCarlemanAt g hg ↔ f =ᶠ[𝓝 0] g := by
  rw [DenjoyCarlemanGerm.ext_iff, coe_ofIsDenjoyCarlemanAt, coe_ofIsDenjoyCarlemanAt, Germ.coe_eq]

/-- Every Denjoy–Carleman germ is represented by a function in `C^M(ball 0 r)` for some `r > 0`. -/
theorem DenjoyCarlemanGerm.exists_ball_rep (u : DenjoyCarlemanGerm M d) :
    ∃ (r : ℝ) (hr : 0 < r) (f : (Fin d → ℝ) → ℝ) (hf : IsDenjoyCarlemanOn M (ball 0 r) f),
      u = ofIsDenjoyCarlemanAt f (hf.isDenjoyCarlemanAt isOpen_ball (mem_ball_self hr)) := by
  obtain ⟨f, ⟨U, hU_nhds, _, hU_dc⟩, hu⟩ := u.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨r, hr, f, hU_dc.mono hball, ?_⟩
  ext
  exact hu.symm

/-- Constant functions endow `DenjoyCarlemanGerm M d` with its canonical `ℝ`-algebra structure. -/
instance instAlgebraDenjoyCarlemanGerm : Algebra ℝ (DenjoyCarlemanGerm M d) :=
  RingHom.toAlgebra
    { toFun c := ofIsDenjoyCarlemanAt (fun _ ↦ c)
        ((isDenjoyCarlemanOn_const Fact.out c).isDenjoyCarlemanAt isOpen_univ (Set.mem_univ 0))
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_algebraMap (c : ℝ) :
    ((algebraMap ℝ (DenjoyCarlemanGerm M d) c : DenjoyCarlemanGerm M d) :
      Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = Germ.const c := rfl

@[simp, norm_cast]
theorem DenjoyCarlemanGerm.coe_smul (c : ℝ) (u : DenjoyCarlemanGerm M d) :
    ((c • u : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
      c • (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) := by
  obtain ⟨f, _, hu⟩ := u.2
  rw [Algebra.smul_def, DenjoyCarlemanGerm.coe_mul, DenjoyCarlemanGerm.coe_algebraMap, ← hu,
    ← Germ.coe_smul]
  exact (Germ.coe_mul (fun _ ↦ c) f).symm.trans
    (Germ.coe_eq.mpr (.of_forall fun _ ↦ smul_eq_mul c _))

theorem ofIsDenjoyCarlemanAt_add {f g : (Fin d → ℝ) → ℝ}
    {hf : IsDenjoyCarlemanAt M 0 f} {hg : IsDenjoyCarlemanAt M 0 g}
    {hfg : IsDenjoyCarlemanAt M 0 (f + g)} :
    ofIsDenjoyCarlemanAt (f + g) hfg = ofIsDenjoyCarlemanAt f hf + ofIsDenjoyCarlemanAt g hg := by
  ext; rfl

theorem ofIsDenjoyCarlemanAt_mul {f g : (Fin d → ℝ) → ℝ}
    {hf : IsDenjoyCarlemanAt M 0 f} {hg : IsDenjoyCarlemanAt M 0 g}
    {hfg : IsDenjoyCarlemanAt M 0 (f * g)} :
    ofIsDenjoyCarlemanAt (f * g) hfg = ofIsDenjoyCarlemanAt f hf * ofIsDenjoyCarlemanAt g hg := by
  ext; rfl

theorem ofIsDenjoyCarlemanAt_smul (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    {hf : IsDenjoyCarlemanAt M 0 f} {hcf : IsDenjoyCarlemanAt M 0 (c • f)} :
    ofIsDenjoyCarlemanAt (c • f) hcf = c • ofIsDenjoyCarlemanAt f hf := by
  ext; rw [coe_ofIsDenjoyCarlemanAt, DenjoyCarlemanGerm.coe_smul, coe_ofIsDenjoyCarlemanAt,
    Germ.coe_smul]

/-! ### Evaluation at `0`, partial derivatives of germs, and local ring structure -/

/-- Evaluation of a Denjoy–Carleman germ at the origin `0 ∈ ℝ^d`, as a ring homomorphism. -/
def evalZero : DenjoyCarlemanGerm M d →+* ℝ where
  toFun u := (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ).liftOn (fun f ↦ f 0) fun _ _ h ↦ h.self_of_nhds
  map_zero' := rfl
  map_one' := rfl
  map_add' u v := by
    obtain ⟨f, _, hu⟩ := u.2; obtain ⟨g, _, hv⟩ := v.2
    change Germ.liftOn ((u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) + (v : Germ (𝓝 (0 : Fin d → ℝ)) ℝ))
      (fun f ↦ f 0) _ = _
    rw [← hu, ← hv, ← Germ.coe_add]; rfl
  map_mul' u v := by
    obtain ⟨f, _, hu⟩ := u.2; obtain ⟨g, _, hv⟩ := v.2
    change Germ.liftOn ((u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) * (v : Germ (𝓝 (0 : Fin d → ℝ)) ℝ))
      (fun f ↦ f 0) _ = _
    rw [← hu, ← hv, ← Germ.coe_mul]; rfl

theorem evalZero_def (u : DenjoyCarlemanGerm M d) :
    evalZero u = (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ).liftOn (fun f ↦ f 0)
      (fun _ _ h ↦ h.self_of_nhds) := rfl

@[simp, grind =]
theorem evalZero_ofIsDenjoyCarlemanAt (f : (Fin d → ℝ) → ℝ) (hf : IsDenjoyCarlemanAt M 0 f) :
    evalZero (ofIsDenjoyCarlemanAt f hf) = f 0 := rfl

@[simp, grind =]
theorem evalZero_algebraMap (c : ℝ) :
    evalZero (algebraMap ℝ (DenjoyCarlemanGerm M d) c) = c := rfl

/-- Evaluation at `0` as an `ℝ`-algebra homomorphism `A_{M, d} →ₐ[ℝ] ℝ`. -/
def evalZeroAlgHom : DenjoyCarlemanGerm M d →ₐ[ℝ] ℝ :=
  { evalZero with commutes' _ := rfl }

@[simp]
theorem coe_evalZeroAlgHom :
    (evalZeroAlgHom (M := M) (d := d) : DenjoyCarlemanGerm M d →+* ℝ) = evalZero := rfl

theorem evalZero_surjective : Function.Surjective (evalZero (M := M) (d := d)) :=
  fun c ↦ ⟨algebraMap ℝ _ c, evalZero_algebraMap c⟩

instance instNontrivialDenjoyCarlemanGerm : Nontrivial (DenjoyCarlemanGerm M d) :=
  ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_arg evalZero h)⟩⟩

/-- Order-`α` partial derivative at the origin `u ↦ ∂^α u(0)`, as an `ℝ`-linear functional on
`DenjoyCarlemanGerm M d`. -/
noncomputable def evalDeriv (α : MultiIndex d) : DenjoyCarlemanGerm M d →ₗ[ℝ] ℝ where
  toFun u := (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ).liftOn (fun f ↦ partialDerivVec ℝ α f 0)
    fun _ _ h ↦ partialDerivVec_congr_of_eventuallyEq h α
  map_add' u v := by
    obtain ⟨r₁, hr₁, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
    obtain ⟨r₂, hr₂, g, hg, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep v
    change partialDerivVec ℝ α (f + g) 0 = partialDerivVec ℝ α f 0 + partialDerivVec ℝ α g 0
    exact partialDerivVec_add
      ((hf.1.contDiffAt (ball_mem_nhds 0 hr₁)).of_le (by norm_cast; exact le_top))
      ((hg.1.contDiffAt (ball_mem_nhds 0 hr₂)).of_le (by norm_cast; exact le_top))
  map_smul' c u := by
    obtain ⟨r, hr, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
    change partialDerivVec ℝ α (c • f) 0 = c • partialDerivVec ℝ α f 0
    exact partialDerivVec_smul c
      ((hf.1.contDiffAt (ball_mem_nhds 0 hr)).of_le (by norm_cast; exact le_top))

theorem evalDeriv_def (α : MultiIndex d) (u : DenjoyCarlemanGerm M d) :
    evalDeriv α u = (u : Germ (𝓝 (0 : Fin d → ℝ)) ℝ).liftOn (fun f ↦ partialDerivVec ℝ α f 0)
      (fun _ _ h ↦ partialDerivVec_congr_of_eventuallyEq h α) := rfl

@[simp, grind =]
theorem evalDeriv_ofIsDenjoyCarlemanAt (α : MultiIndex d) (f : (Fin d → ℝ) → ℝ)
    (hf : IsDenjoyCarlemanAt M 0 f) :
    evalDeriv α (ofIsDenjoyCarlemanAt f hf) = partialDerivVec ℝ α f 0 := rfl

@[simp, grind =]
theorem evalDeriv_zero_index (u : DenjoyCarlemanGerm M d) :
    evalDeriv 0 u = evalZero u := by
  obtain ⟨r, hr, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
  simp [partialDerivVec_zero]

@[simp]
theorem evalDeriv_algebraMap (α : MultiIndex d) (c : ℝ) :
    evalDeriv α (algebraMap ℝ (DenjoyCarlemanGerm M d) c) = if α = 0 then c else 0 :=
  partialDerivVec_const c α 0

/-- Multi-index Leibniz rule for `evalDeriv` on `DenjoyCarlemanGerm M d`. -/
theorem evalDeriv_mul (α : MultiIndex d) (u v : DenjoyCarlemanGerm M d) :
    evalDeriv α (u * v) =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℝ) * evalDeriv β u * evalDeriv (α - β) v := by
  obtain ⟨r₁, hr₁, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
  obtain ⟨r₂, hr₂, g, hg, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep v
  have hmul : IsDenjoyCarlemanAt M 0 (f * g) :=
    ((hf.mono (ball_subset_ball (min_le_left _ _))).mul Fact.out isOpen_ball
      (hg.mono (ball_subset_ball (min_le_right _ _)))).isDenjoyCarlemanAt isOpen_ball
      (mem_ball_self (lt_min hr₁ hr₂))
  rw [← ofIsDenjoyCarlemanAt_mul (hfg := hmul), evalDeriv_ofIsDenjoyCarlemanAt]
  simpa using partialDerivVec_mul α
    ((hf.1.contDiffAt (ball_mem_nhds 0 hr₁)).of_le (by norm_cast; exact le_top))
    ((hg.1.contDiffAt (ball_mem_nhds 0 hr₂)).of_le (by norm_cast; exact le_top))

/-- Coordinate germ `x_i ∈ DenjoyCarlemanGerm M d`. -/
def coordGerm (i : Fin d) : DenjoyCarlemanGerm M d :=
  ofIsDenjoyCarlemanAt (fun x ↦ x i)
    ((isDenjoyCarlemanOn_proj Fact.out i).isDenjoyCarlemanAt isOpen_univ (Set.mem_univ 0))

@[simp, grind =]
theorem evalZero_coordGerm (i : Fin d) :
    evalZero (coordGerm i : DenjoyCarlemanGerm M d) = 0 := rfl

@[simp]
theorem evalDeriv_coordGerm (α : MultiIndex d) (i : Fin d) :
    evalDeriv α (coordGerm i : DenjoyCarlemanGerm M d) =
      if α = Pi.single i 1 then 1 else 0 := by
  rw [coordGerm, evalDeriv_ofIsDenjoyCarlemanAt, partialDerivVec_proj]
  by_cases h0 : α = 0
  · subst h0
    have hne : (0 : MultiIndex d) ≠ Pi.single i 1 := fun h ↦ by
      have := congr_fun h i; simp at this
    simp [hne]
  · simp [h0]

/-- Canonical `ℝ`-algebra embedding of multivariate polynomials into `DenjoyCarlemanGerm M d`. -/
noncomputable def mvPolynomialToGerm : MvPolynomial (Fin d) ℝ →ₐ[ℝ] DenjoyCarlemanGerm M d :=
  MvPolynomial.aeval coordGerm

@[simp]
theorem mvPolynomialToGerm_X (i : Fin d) :
    mvPolynomialToGerm (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) =
      (coordGerm i : DenjoyCarlemanGerm M d) :=
  MvPolynomial.aeval_X coordGerm i

theorem mvPolynomialToGerm_C (c : ℝ) :
    mvPolynomialToGerm (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) =
      algebraMap ℝ (DenjoyCarlemanGerm M d) c :=
  MvPolynomial.aeval_C coordGerm c

/-- A Denjoy–Carleman germ is a unit in `DenjoyCarlemanGerm M d` if and only if its value at `0`
is nonzero. -/
theorem isUnit_iff_evalZero_ne_zero {u : DenjoyCarlemanGerm M d} :
    IsUnit u ↔ evalZero u ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h0 ↦ ?_⟩
  · exact (h.map evalZero).ne_zero h0
  · obtain ⟨r, hr, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
    have hf0 : f 0 ≠ 0 := h0
    have hcont : ContinuousAt f 0 :=
      (hf.1.contDiffAt (ball_mem_nhds 0 hr)).continuousAt
    obtain ⟨δ, hδ, hsub_ne⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hf0)
    let ρ := min r δ
    have hρ : 0 < ρ := lt_min hr hδ
    have hf_ρ : IsDenjoyCarlemanOn M (ball 0 ρ) f :=
      hf.mono (ball_subset_ball (min_le_left _ _))
    have hne_ρ : ∀ x ∈ ball (0 : Fin d → ℝ) ρ, f x ≠ 0 :=
      fun x hx ↦ hsub_ne (ball_subset_ball (min_le_right _ _) hx)
    have hinv_dc : IsDenjoyCarlemanAt M 0 f⁻¹ :=
      (hf_ρ.inv Fact.out isOpen_ball hne_ρ).isDenjoyCarlemanAt isOpen_ball (mem_ball_self hρ)
    let v := ofIsDenjoyCarlemanAt f⁻¹ hinv_dc
    refine isUnit_iff_exists_inv.mpr ⟨v, ?_⟩
    ext
    rw [DenjoyCarlemanGerm.coe_mul, DenjoyCarlemanGerm.coe_one, coe_ofIsDenjoyCarlemanAt,
      coe_ofIsDenjoyCarlemanAt, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
    filter_upwards [ball_mem_nhds (0 : Fin d → ℝ) hρ] with x hx
    exact mul_inv_cancel₀ (hne_ρ x hx)

/-- `DenjoyCarlemanGerm M d` is a local ring whose nonunits are the germs vanishing at `0`. -/
instance instIsLocalRing : IsLocalRing (DenjoyCarlemanGerm M d) :=
  IsLocalRing.of_nonunits_add fun _ _ ha hb ↦ by
    rw [mem_nonunits_iff, isUnit_iff_evalZero_ne_zero, not_not] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]

/-- The maximal ideal of `DenjoyCarlemanGerm M d` is the kernel of `evalZero`. -/
theorem maximalIdeal_eq_ker_evalZero :
    IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) = RingHom.ker evalZero := by
  ext u
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_evalZero_ne_zero, not_not,
    RingHom.mem_ker]

@[grind =]
theorem mem_maximalIdeal_iff {u : DenjoyCarlemanGerm M d} :
    u ∈ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ↔ evalZero u = 0 := by
  rw [maximalIdeal_eq_ker_evalZero, RingHom.mem_ker]

theorem coordGerm_mem_maximalIdeal (i : Fin d) :
    (coordGerm i : DenjoyCarlemanGerm M d) ∈
      IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) := by
  rw [mem_maximalIdeal_iff, evalZero_coordGerm]

private lemma coe_finset_sum_germ {ι : Type*} (s : Finset ι)
    (F : ι → DenjoyCarlemanGerm M d) :
    ((∑ i ∈ s, F i : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
      ∑ i ∈ s, (F i : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) :=
  map_sum (denjoyCarlemanGermSubring M d).subtype F s

private lemma germ_coe_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → (Fin d → ℝ) → ℝ) :
    (∑ i ∈ s, (g i : Germ (𝓝 (0 : Fin d → ℝ)) ℝ)) =
      ((fun x ↦ ∑ i ∈ s, g i x : (Fin d → ℝ) → ℝ) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ih, ← Germ.coe_add]
    congr 1; ext x; simp [Finset.sum_insert has]

/-- Under `IsDiffStable M`, every germ vanishing at `0` decomposes via Hadamard radial division
as `∑ i, coordGerm i * q_i`, so `maximalIdeal = Ideal.span (Set.range coordGerm)`. -/
theorem maximalIdeal_eq_span_coordGerm (hD : IsDiffStable M) :
    IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) =
      Ideal.span (Set.range (coordGerm : Fin d → DenjoyCarlemanGerm M d)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro u hu
    rw [mem_maximalIdeal_iff] at hu
    obtain ⟨r, hr, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
    have hf0 : f 0 = 0 := hu
    let q : Fin d → DenjoyCarlemanGerm M d := fun i ↦
      ofIsDenjoyCarlemanAt (hadamardRadialQuot i f)
        ((isDenjoyCarlemanOn_hadamardRadialQuot Fact.out hD hf i).isDenjoyCarlemanAt
          isOpen_ball (mem_ball_self hr))
    have hdecomp : ofIsDenjoyCarlemanAt f (hf.isDenjoyCarlemanAt isOpen_ball (mem_ball_self hr)) =
        ∑ i : Fin d, coordGerm i * q i := by
      ext
      rw [coe_ofIsDenjoyCarlemanAt, coe_finset_sum_germ]
      have hmul_coe : ∀ i : Fin d,
          ((coordGerm i * q i : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
            ((fun x : Fin d → ℝ ↦ x i * hadamardRadialQuot i f x) :
              Germ (𝓝 (0 : Fin d → ℝ)) ℝ) :=
        fun i ↦ by
          rw [DenjoyCarlemanGerm.coe_mul, coordGerm, coe_ofIsDenjoyCarlemanAt,
            coe_ofIsDenjoyCarlemanAt, ← Germ.coe_mul]
          rfl
      simp only [hmul_coe]
      rw [germ_coe_finset_sum, Germ.coe_eq]
      filter_upwards [ball_mem_nhds (0 : Fin d → ℝ) hr] with x hx
      have h := sum_mul_hadamardRadialQuot_eq
        (hf.1.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞)) hx
      simpa [hf0] using h.symm
    rw [hdecomp]
    exact Ideal.sum_mem _ fun i _ ↦
      Ideal.mul_mem_right (q i) _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact coordGerm_mem_maximalIdeal i

end GermRing

/-! ### Formal Taylor map, quasianalytic injectivity, and jet filtration (`eq:algebra-jets`) -/

section FormalTaylorAndJets

variable {M : ℕ → ℝ} {d : ℕ} [Fact (IsWeightSeq M)]

/-- Underlying formal Taylor series map `DenjoyCarlemanGerm M d → MvPowerSeries (Fin d) ℝ`. -/
noncomputable def formalTaylorSeries (u : DenjoyCarlemanGerm M d) :
    MvPowerSeries (Fin d) ℝ :=
  fun m ↦ ((MultiIndex.factorial (Finsupp.equivFunOnFinite m) : ℝ))⁻¹ *
    evalDeriv (Finsupp.equivFunOnFinite m) u

theorem coeff_formalTaylorSeries (m : Fin d →₀ ℕ) (u : DenjoyCarlemanGerm M d) :
    MvPowerSeries.coeff m (formalTaylorSeries u) =
      ((MultiIndex.factorial (Finsupp.equivFunOnFinite m) : ℝ))⁻¹ *
        evalDeriv (Finsupp.equivFunOnFinite m) u :=
  rfl

/-- Formal Taylor series homomorphism `T : DenjoyCarlemanGerm M d →+* MvPowerSeries (Fin d) ℝ`
with coefficients `coeff m (T u) = (m!)⁻¹ * ∂^m u(0)`. -/
noncomputable def formalTaylorHom :
    DenjoyCarlemanGerm M d →+* MvPowerSeries (Fin d) ℝ where
  toFun := formalTaylorSeries
  map_zero' := by
    ext m; rw [coeff_formalTaylorSeries, map_zero, mul_zero, map_zero]
  map_one' := by
    ext m
    rw [coeff_formalTaylorSeries, MvPowerSeries.coeff_one]
    change ((MultiIndex.factorial (Finsupp.equivFunOnFinite m) : ℝ))⁻¹ *
      evalDeriv (Finsupp.equivFunOnFinite m) (algebraMap ℝ (DenjoyCarlemanGerm M d) 1) = _
    rw [evalDeriv_algebraMap]
    by_cases hm : m = 0
    · subst hm
      have h0 : Finsupp.equivFunOnFinite (0 : Fin d →₀ ℕ) = 0 := rfl
      simp [h0]
    · have hne : Finsupp.equivFunOnFinite m ≠ (0 : MultiIndex d) := fun h ↦
        hm (Finsupp.ext fun i ↦ congr_fun h i)
      simp [hm, hne]
  map_add' u v := by
    ext m; rw [map_add, coeff_formalTaylorSeries, coeff_formalTaylorSeries,
      coeff_formalTaylorSeries, map_add, mul_add]
  map_mul' u v := by
    classical
    ext m
    rw [coeff_formalTaylorSeries, MvPowerSeries.coeff_mul, evalDeriv_mul]
    simp only [coeff_formalTaylorSeries]
    let α : MultiIndex d := Finsupp.equivFunOnFinite m
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun β _ ↦ (MultiIndex.equivFinsupp β, MultiIndex.equivFinsupp (α - β)))
      ?_ ?_ ?_ ?_
    · intro β hβ
      have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
      rw [Finset.mem_antidiagonal]
      ext i
      simpa [α] using Nat.add_sub_of_le (hβle i)
    · intro β₁ _ β₂ _ heq
      exact MultiIndex.equivFinsupp.injective (Prod.mk.inj heq).1
    · rintro ⟨m₁, m₂⟩ hp
      rw [Finset.mem_antidiagonal] at hp
      refine ⟨Finsupp.equivFunOnFinite m₁, ?_, ?_⟩
      · rw [MultiIndex.mem_iicFinset_iff]
        intro i
        have hi : m₁ i + m₂ i = m i := by simpa using DFunLike.congr_fun hp i
        change m₁ i ≤ m i
        omega
      · ext i
        · simp [MultiIndex.equivFinsupp_apply]
        · have hi : m₁ i + m₂ i = m i := by simpa using DFunLike.congr_fun hp i
          change m i - m₁ i = m₂ i
          omega
    · intro β hβ
      have hβle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
      have hch := MultiIndex.cast_choose_eq_div (𝕜 := ℝ) hβle
      have hfac0 : (α.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero α
      simp only [MultiIndex.equivFinsupp_def, Equiv.apply_symm_apply]
      change (α.factorial : ℝ)⁻¹ *
          ((α.choose β : ℝ) * evalDeriv β u * evalDeriv (α - β) v) =
        ((β.factorial : ℝ)⁻¹ * evalDeriv β u) *
          (((α - β).factorial : ℝ)⁻¹ * evalDeriv (α - β) v)
      rw [hch]
      field_simp [hfac0, MultiIndex.cast_factorial_ne_zero β,
        MultiIndex.cast_factorial_ne_zero (α - β)]

/-- Coefficient formula for `formalTaylorHom`. -/
@[simp]
theorem coeff_formalTaylorHom (m : Fin d →₀ ℕ) (u : DenjoyCarlemanGerm M d) :
    MvPowerSeries.coeff m (formalTaylorHom u) =
      ((MultiIndex.factorial (Finsupp.equivFunOnFinite m) : ℝ))⁻¹ *
        evalDeriv (Finsupp.equivFunOnFinite m) u :=
  rfl

@[simp, grind =]
theorem constantCoeff_formalTaylorHom (u : DenjoyCarlemanGerm M d) :
    MvPowerSeries.constantCoeff (formalTaylorHom u) = evalZero u := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalTaylorHom]
  change ((MultiIndex.factorial (0 : MultiIndex d) : ℝ))⁻¹ * evalDeriv 0 u = evalZero u
  simp

@[simp]
theorem formalTaylorHom_algebraMap (c : ℝ) :
    formalTaylorHom (algebraMap ℝ (DenjoyCarlemanGerm M d) c) =
      (MvPowerSeries.C c : MvPowerSeries (Fin d) ℝ) := by
  ext m
  rw [coeff_formalTaylorHom, evalDeriv_algebraMap, MvPowerSeries.coeff_C]
  by_cases hm : m = 0
  · subst hm
    have h0 : Finsupp.equivFunOnFinite (0 : Fin d →₀ ℕ) = 0 := rfl
    simp [h0]
  · have hne : Finsupp.equivFunOnFinite m ≠ (0 : MultiIndex d) := fun h ↦
      hm (Finsupp.ext fun i ↦ congr_fun h i)
    simp [hm, hne]

/-- Formal Taylor series homomorphism as an `ℝ`-algebra homomorphism. -/
noncomputable def formalTaylorAlgHom :
    DenjoyCarlemanGerm M d →ₐ[ℝ] MvPowerSeries (Fin d) ℝ :=
  { formalTaylorHom with commutes' := formalTaylorHom_algebraMap }

@[simp]
theorem coe_formalTaylorAlgHom :
    ((formalTaylorAlgHom : DenjoyCarlemanGerm M d →ₐ[ℝ] MvPowerSeries (Fin d) ℝ) :
      DenjoyCarlemanGerm M d →+* MvPowerSeries (Fin d) ℝ) = formalTaylorHom := rfl

@[simp]
theorem formalTaylorHom_coordGerm (i : Fin d) :
    formalTaylorHom (coordGerm i : DenjoyCarlemanGerm M d) = MvPowerSeries.X i := by
  ext m
  rw [coeff_formalTaylorHom, evalDeriv_coordGerm, MvPowerSeries.coeff_X]
  by_cases hm : m = Finsupp.single i 1
  · subst hm
    have h1 : Finsupp.equivFunOnFinite (Finsupp.single i 1 : Fin d →₀ ℕ) = Pi.single i 1 := by
      ext j; simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
    simp [h1]
  · have hne : Finsupp.equivFunOnFinite m ≠ (Pi.single i 1 : MultiIndex d) := fun h ↦
      hm (Finsupp.ext fun j ↦ by
        simpa [Pi.single_apply, Finsupp.single_apply, eq_comm] using congr_fun h j)
    simp [hm, hne]

/-- Compatibility of `formalTaylorHom` with the multivariate polynomial embedding:
`formalTaylorHom (mvPolynomialToGerm p) = (p : MvPowerSeries (Fin d) ℝ)`. -/
@[simp]
theorem formalTaylorHom_mvPolynomialToGerm (p : MvPolynomial (Fin d) ℝ) :
    formalTaylorHom (mvPolynomialToGerm p : DenjoyCarlemanGerm M d) =
      (p : MvPowerSeries (Fin d) ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [mvPolynomialToGerm_C, formalTaylorHom_algebraMap, MvPolynomial.coe_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p i hp =>
    rw [map_mul, mvPolynomialToGerm_X, map_mul, hp, formalTaylorHom_coordGerm,
      MvPolynomial.coe_mul, MvPolynomial.coe_X]

instance instIsLocalHomFormalTaylorHom :
    IsLocalHom (formalTaylorHom (M := M) (d := d)) where
  map_nonunit u hunit := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_formalTaylorHom, isUnit_iff_ne_zero]
      at hunit
    exact isUnit_iff_evalZero_ne_zero.mpr hunit

private lemma map_maximalIdeal_formalTaylorHom_le :
    Ideal.map (formalTaylorHom (M := M) (d := d))
      (IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d)) ≤
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℝ) := by
  rw [Ideal.map_le_iff_le_comap]
  intro u hu
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_formalTaylorHom, isUnit_iff_ne_zero,
    not_not]
  exact mem_maximalIdeal_iff.mp hu

private lemma ideal_pow_mono {R : Type*} [CommSemiring R] {I J : Ideal R} (h : I ≤ J) :
    ∀ k : ℕ, I ^ k ≤ J ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ]
    refine Submodule.mul_le.mpr fun x hx y hy ↦ Submodule.mul_mem_mul (ideal_pow_mono h k hx) (h hy)

/-- **Quasianalytic injectivity of the formal Taylor homomorphism**: when `M` is quasianalytic,
`formalTaylorHom : DenjoyCarlemanGerm M d →+* MvPowerSeries (Fin d) ℝ` is injective. -/
theorem formalTaylorHom_injective (hqa : IsQuasianalyticWeight M) :
    Function.Injective (formalTaylorHom (M := M) (d := d)) := by
  rw [injective_iff_map_eq_zero]
  intro u h0
  obtain ⟨r, hr, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
  have hderiv0 : ∀ α : MultiIndex d, partialDerivVec ℝ α f 0 = 0 := by
    intro α
    have hc := congr_arg (MvPowerSeries.coeff (MultiIndex.equivFinsupp α)) h0
    rw [coeff_formalTaylorHom, map_zero] at hc
    simp only [MultiIndex.equivFinsupp_def, Equiv.apply_symm_apply,
      evalDeriv_ofIsDenjoyCarlemanAt, mul_eq_zero, inv_eq_zero,
      MultiIndex.cast_factorial_ne_zero, false_or] at hc
    exact hc
  have hev := IsDenjoyCarlemanAt.eventuallyEq_zero_of_forall_partialDerivVec_eq_zero
    Fact.out hqa (hf.isDenjoyCarlemanAt isOpen_ball (mem_ball_self hr)) hderiv0
  ext
  rw [coe_ofIsDenjoyCarlemanAt, DenjoyCarlemanGerm.coe_zero, ← Germ.coe_zero, Germ.coe_eq]
  exact hev

/-- When `M` is quasianalytic, the local germ ring `DenjoyCarlemanGerm M d` is an integral
domain. -/
theorem isDomain_of_isQuasianalyticWeight (hqa : IsQuasianalyticWeight M) :
    IsDomain (DenjoyCarlemanGerm M d) := by
  have : NoZeroDivisors (DenjoyCarlemanGerm M d) :=
    ⟨fun {u v} huv ↦ by
      have hT : formalTaylorHom u * formalTaylorHom v = 0 := by
        rw [← map_mul, huv, map_zero]
      rcases mul_eq_zero.mp hT with hu | hv
      · exact Or.inl (formalTaylorHom_injective hqa (hu.trans (map_zero _).symm))
      · exact Or.inr (formalTaylorHom_injective hqa (hv.trans (map_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

private lemma coeff_X_mul_mvPowerSeries (i : Fin d) (Q : MvPowerSeries (Fin d) ℝ)
    (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X i * Q) =
      if m i = 0 then 0 else MvPowerSeries.coeff (m - Finsupp.single i 1) Q := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases hmi : m i = 0
  · rw [ite_eq_left hmi]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [MvPowerSeries.coeff_X]
    split_ifs with hp1
    · exfalso
      have hi := DFunLike.congr_fun hp i
      rw [hp1, Finsupp.add_apply, Finsupp.single_eq_same, hmi] at hi
      omega
    · exact zero_mul _
  · rw [ite_eq_right hmi]
    have hpos : 0 < m i := Nat.pos_of_ne_zero hmi
    have hmem : (Finsupp.single i 1, m - Finsupp.single i 1) ∈ Finset.antidiagonal m := by
      rw [Finset.mem_antidiagonal]
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp; omega
      · simp [hji]
    rw [Finset.sum_eq_single (Finsupp.single i 1, m - Finsupp.single i 1)]
    · rw [MvPowerSeries.coeff_index_single_self_X, one_mul]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      rw [MvPowerSeries.coeff_X]
      split_ifs with ha
      · exfalso
        apply hne
        subst ha
        ext j
        · rfl
        · have hj := DFunLike.congr_fun hab j
          simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢
          omega
      · exact zero_mul _
    · intro hnot; exact absurd hmem hnot

private lemma finsupp_degree_eq_multiIndex_degree (m : Fin d →₀ ℕ) :
    m.degree = MultiIndex.degree (Finsupp.equivFunOnFinite m) := by
  rw [MultiIndex.degree_equivFunOnFinite]
  rfl

/-- Characterization of powers of the maximal ideal in `MvPowerSeries (Fin d) ℝ` by vanishing of
coefficients below total degree `k`. -/
theorem mem_pow_maximalIdeal_mvPowerSeries_iff {k : ℕ} {P : MvPowerSeries (Fin d) ℝ} :
    P ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℝ) ^ k ↔
      ∀ m : Fin d →₀ ℕ, m.degree < k → MvPowerSeries.coeff m P = 0 := by
  have hmax : ∀ Q : MvPowerSeries (Fin d) ℝ,
      Q ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℝ) ↔
        MvPowerSeries.constantCoeff Q = 0 := fun Q ↦ by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not]
  constructor
  · intro hP
    induction hP using Submodule.pow_induction_on_left' with
    | algebraMap r => intro _ hm; exact absurd hm (Nat.not_lt_zero _)
    | add x y _ _ _ hx hy =>
      intro m hm; rw [map_add, hx m hm, hy m hm, add_zero]
    | mem_mul x hx n y _ hy =>
      intro m hm
      classical
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, (hmax x).mp hx, zero_mul]
      · have hdeg1 : 1 ≤ p.1.degree := by
          by_contra! h0
          have h0' : MultiIndex.degree (Finsupp.equivFunOnFinite p.1) = 0 := by
            rw [← finsupp_degree_eq_multiIndex_degree]; omega
          have heq0 := MultiIndex.eq_zero_of_degree_eq_zero h0'
          exact hp1 (Finsupp.ext fun i ↦ congr_fun heq0 i)
        have hdeg_add : p.1.degree + p.2.degree = m.degree := by
          rw [← hp, map_add]
        rw [hy p.2 (by omega), mul_zero]
  · induction k generalizing P with
    | zero => intro _; simp
    | succ k ih =>
      intro hvan
      classical
      have hex_pos : ∀ (m : Fin d →₀ ℕ), m ≠ 0 → ∃ i : Fin d, 0 < m i := fun m hm ↦ by
        by_contra! hall
        exact hm (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (hall i))
      let firstIdx : (Fin d →₀ ℕ) → Option (Fin d) := fun m ↦
        if hm : m ≠ 0 then some (Fin.find (fun i : Fin d ↦ 0 < m i) (hex_pos m hm)) else none
      have hfirst_eq : ∀ (m : Fin d →₀ ℕ) (hm : m ≠ 0),
          firstIdx m = some (Fin.find (fun i : Fin d ↦ 0 < m i) (hex_pos m hm)) :=
        fun m hm ↦ dite_eq_left hm
      let Q : Fin d → MvPowerSeries (Fin d) ℝ := fun i n ↦
        if firstIdx (n + Finsupp.single i 1) = some i
        then MvPowerSeries.coeff (n + Finsupp.single i 1) P
        else 0
      have hQ_mem : ∀ i : Fin d,
          Q i ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℝ) ^ k := by
        intro i
        refine ih fun n hn ↦ ?_
        change (if firstIdx (n + Finsupp.single i 1) = some i
          then MvPowerSeries.coeff (n + Finsupp.single i 1) P else 0) = 0
        split_ifs
        · refine hvan _ ?_
          rw [map_add, Finsupp.degree_single]
          omega
        · rfl
      have hP_eq : P = ∑ i : Fin d, MvPowerSeries.X i * Q i := by
        ext m
        rw [map_sum]
        by_cases hm0 : m = 0
        · subst hm0
          rw [hvan 0 (Nat.zero_lt_succ k)]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
            MvPowerSeries.constantCoeff_X, zero_mul]
        · let i₀ := Fin.find (fun i : Fin d ↦ 0 < m i) (hex_pos m hm0)
          have hi₀_pos : 0 < m i₀ :=
            Fin.find_spec (p := fun i : Fin d ↦ 0 < m i) (hex_pos m hm0)
          have hfirst_m : firstIdx m = some i₀ := hfirst_eq m hm0
          rw [Finset.sum_eq_single i₀]
          · rw [coeff_X_mul_mvPowerSeries, ite_eq_right hi₀_pos.ne']
            have hsub : m - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = m := by
              ext j
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hji : i₀ = j
              · subst hji; simp; omega
              · simp [hji]
            change MvPowerSeries.coeff m P = Q i₀ (m - Finsupp.single i₀ 1)
            dsimp only [Q]
            rw [hsub, hfirst_m, ite_eq_left rfl]
          · intro i _ hne
            rw [coeff_X_mul_mvPowerSeries]
            split_ifs with hmi
            · rfl
            · have hpos : 0 < m i := Nat.pos_of_ne_zero hmi
              have hsub : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
                ext j
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                by_cases hji : i = j
                · subst hji; simp; omega
                · simp [hji]
              change Q i (m - Finsupp.single i 1) = 0
              dsimp only [Q]
              rw [hsub, hfirst_m, ite_eq_right (fun hc ↦ hne (Option.some.inj hc).symm)]
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      rw [hP_eq, pow_succ']
      refine Ideal.sum_mem _ fun i _ ↦ Submodule.mul_mem_mul ?_ (hQ_mem i)
      rw [hmax, MvPowerSeries.constantCoeff_X]

/-- **Exact jet filtration comparison (`eq:algebra-jets`)**: under `IsDiffStable M`, a germ
`u ∈ DenjoyCarlemanGerm M d` belongs to `𝔪 ^ k` if and only if its formal Taylor series
`formalTaylorHom u` belongs to `𝔫 ^ k`, equivalently iff `evalDeriv α u = 0` for all `|α| < k`. -/
theorem mem_pow_maximalIdeal_iff_formalTaylorHom (hD : IsDiffStable M) {k : ℕ}
    {u : DenjoyCarlemanGerm M d} :
    u ∈ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k ↔
      formalTaylorHom u ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℝ) ^ k := by
  constructor
  · intro hu
    have hmem : formalTaylorHom u ∈
        Ideal.map formalTaylorHom (IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k) :=
      Ideal.mem_map_of_mem _ hu
    rw [Ideal.map_pow] at hmem
    exact ideal_pow_mono map_maximalIdeal_formalTaylorHom_le k hmem
  · induction k generalizing u with
    | zero => intro _; simp
    | succ k ih =>
      intro hT
      rw [mem_pow_maximalIdeal_mvPowerSeries_iff] at hT
      obtain ⟨r, hr, f, hf, rfl⟩ := DenjoyCarlemanGerm.exists_ball_rep u
      have hf_zero : ∀ α : MultiIndex d, α.degree < k + 1 → partialDerivVec ℝ α f 0 = 0 := by
        intro α hα
        have hm_deg : (MultiIndex.equivFinsupp α).degree = α.degree := by
          rw [finsupp_degree_eq_multiIndex_degree, MultiIndex.equivFinsupp_def,
            Equiv.apply_symm_apply]
        have hc := hT (MultiIndex.equivFinsupp α) (by omega)
        rw [coeff_formalTaylorHom] at hc
        simp only [MultiIndex.equivFinsupp_def, Equiv.apply_symm_apply,
          evalDeriv_ofIsDenjoyCarlemanAt, mul_eq_zero, inv_eq_zero,
          MultiIndex.cast_factorial_ne_zero, false_or] at hc
        exact hc
      let q : Fin d → DenjoyCarlemanGerm M d := fun i ↦
        ofIsDenjoyCarlemanAt (hadamardRadialQuot i f)
          ((isDenjoyCarlemanOn_hadamardRadialQuot Fact.out hD hf i).isDenjoyCarlemanAt
            isOpen_ball (mem_ball_self hr))
      have hq_mem : ∀ i : Fin d,
          q i ∈ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k := by
        intro i
        refine ih (mem_pow_maximalIdeal_mvPowerSeries_iff.mpr fun m hm ↦ ?_)
        rw [coeff_formalTaylorHom]
        simp only [q, evalDeriv_ofIsDenjoyCarlemanAt]
        rw [partialDerivVec_hadamardRadialQuot_zero isOpen_ball (mem_ball_self hr) hf.1 i]
        have hdeg_m : MultiIndex.degree (Finsupp.equivFunOnFinite m) = m.degree :=
          (finsupp_degree_eq_multiIndex_degree m).symm
        have hdeg_add : MultiIndex.degree (Finsupp.equivFunOnFinite m + Pi.single i 1) < k + 1 := by
          rw [MultiIndex.degree_add, hdeg_m, MultiIndex.degree_single]; omega
        rw [hf_zero _ hdeg_add, mul_zero, mul_zero]
      have hdecomp : ofIsDenjoyCarlemanAt f (hf.isDenjoyCarlemanAt isOpen_ball (mem_ball_self hr)) =
          ∑ i : Fin d, coordGerm i * q i := by
        ext
        rw [coe_ofIsDenjoyCarlemanAt, coe_finset_sum_germ]
        have hmul_coe : ∀ i : Fin d,
            ((coordGerm i * q i : DenjoyCarlemanGerm M d) : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) =
              ((fun x : Fin d → ℝ ↦ x i * hadamardRadialQuot i f x) :
                Germ (𝓝 (0 : Fin d → ℝ)) ℝ) :=
          fun i ↦ by
            rw [DenjoyCarlemanGerm.coe_mul, coordGerm, coe_ofIsDenjoyCarlemanAt,
              coe_ofIsDenjoyCarlemanAt, ← Germ.coe_mul]
            rfl
        simp only [hmul_coe]
        rw [germ_coe_finset_sum, Germ.coe_eq]
        filter_upwards [ball_mem_nhds (0 : Fin d → ℝ) hr] with x hx
        have h := sum_mul_hadamardRadialQuot_eq
          (hf.1.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞)) hx
        have hf0 : f 0 = 0 := by
          simpa [partialDerivVec_zero] using hf_zero 0 (by simp)
        simpa [hf0] using h.symm
      rw [hdecomp, pow_succ']
      exact Ideal.sum_mem _ fun i _ ↦
        Submodule.mul_mem_mul (coordGerm_mem_maximalIdeal i) (hq_mem i)

theorem mem_pow_maximalIdeal_iff_evalDeriv_eq_zero (hD : IsDiffStable M) {k : ℕ}
    {u : DenjoyCarlemanGerm M d} :
    u ∈ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k ↔
      ∀ α : MultiIndex d, α.degree < k → evalDeriv α u = 0 := by
  rw [mem_pow_maximalIdeal_iff_formalTaylorHom hD, mem_pow_maximalIdeal_mvPowerSeries_iff]
  constructor
  · intro h α hα
    have hm_deg : (MultiIndex.equivFinsupp α).degree = α.degree := by
      rw [finsupp_degree_eq_multiIndex_degree, MultiIndex.equivFinsupp_def,
        Equiv.apply_symm_apply]
    have hc := h (MultiIndex.equivFinsupp α) (by omega)
    rw [coeff_formalTaylorHom] at hc
    simp only [MultiIndex.equivFinsupp_def, Equiv.apply_symm_apply,
      mul_eq_zero, inv_eq_zero, MultiIndex.cast_factorial_ne_zero, false_or] at hc
    exact hc
  · intro h m hm
    rw [coeff_formalTaylorHom, h (Finsupp.equivFunOnFinite m)
      (by rwa [← finsupp_degree_eq_multiIndex_degree]), mul_zero]

/-- Under `IsDiffStable M` and `IsQuasianalyticWeight M`, the intersection of all powers of the
maximal ideal of `DenjoyCarlemanGerm M d` is `{0}`. -/
theorem iInf_pow_maximalIdeal_eq_bot (hD : IsDiffStable M) (hqa : IsQuasianalyticWeight M) :
    (⨅ k : ℕ, IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Ideal.mem_bot]
  apply formalTaylorHom_injective hqa
  rw [map_zero]
  ext m
  rw [MvPowerSeries.coeff_zero]
  have hmem : u ∈ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ (m.degree + 1) :=
    (Ideal.mem_iInf.mp hu) (m.degree + 1)
  exact ((mem_pow_maximalIdeal_iff_formalTaylorHom hD).mp hmem |>
    mem_pow_maximalIdeal_mvPowerSeries_iff.mp) m (Nat.lt_succ_self _)

/-- Truncating `formalTaylorHom u` at total degree `k` gives a polynomial germ congruent to `u`
modulo `𝔪 ^ k`. -/
theorem sub_mvPolynomialToGerm_truncTotal_mem_pow_maximalIdeal (hD : IsDiffStable M) (k : ℕ)
    (u : DenjoyCarlemanGerm M d) :
    u - mvPolynomialToGerm (MvPowerSeries.truncTotal k (formalTaylorHom u)) ∈
      IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k := by
  rw [mem_pow_maximalIdeal_iff_formalTaylorHom hD, mem_pow_maximalIdeal_mvPowerSeries_iff]
  intro m hm
  rw [map_sub, formalTaylorHom_mvPolynomialToGerm, map_sub, MvPolynomial.coeff_coe,
    MvPowerSeries.coeff_truncTotal _ hm, sub_self]

end FormalTaylorAndJets

/-! ### Closed ideals (`def:closedideal`, `rem:ClosedIdealsDef`) and Silva sequential convergence -/

section ClosedIdealsAndSilva

variable {M : ℕ → ℝ} {d : ℕ} [Fact (IsWeightSeq M)]

/-- An ideal `I` of `DenjoyCarlemanGerm M d` is `𝔪`-adically closed (`def:closedideal`) if
`⨅ k : ℕ, (I ⊔ 𝔪 ^ k) = I`. -/
def IsClosedIdeal (I : Ideal (DenjoyCarlemanGerm M d)) : Prop :=
  (⨅ k : ℕ, (I ⊔ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k)) = I

theorem isClosedIdeal_def (I : Ideal (DenjoyCarlemanGerm M d)) :
    IsClosedIdeal I =
      ((⨅ k : ℕ, (I ⊔ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k)) = I) :=
  rfl

@[simp, grind =]
theorem isClosedIdeal_iff (I : Ideal (DenjoyCarlemanGerm M d)) :
    IsClosedIdeal I ↔
      (⨅ k : ℕ, (I ⊔ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k)) = I :=
  Iff.rfl

theorem IsClosedIdeal.mem_of_forall_mem_sup_pow {I : Ideal (DenjoyCarlemanGerm M d)}
    (hI : IsClosedIdeal I) {u : DenjoyCarlemanGerm M d}
    (h : ∀ k : ℕ, u ∈ I ⊔ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k) : u ∈ I := by
  rw [← hI, Ideal.mem_iInf]
  exact h

/-- In any Noetherian local ring `R`, every ideal `J` is `𝔪`-adically closed:
`⨅ k : ℕ, (J ⊔ maximalIdeal R ^ k) = J`. -/
private lemma iInf_sup_pow_maximalIdeal_eq_of_isNoetherianLocalRing {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R) :
    (⨅ k : ℕ, (J ⊔ IsLocalRing.maximalIdeal R ^ k)) = J := by
  refine le_antisymm ?_ (le_iInf fun _ ↦ le_sup_left)
  by_cases hJ : J = ⊤
  · subst hJ; simp
  · have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
    have : IsLocalRing (R ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have : IsNoetherianRing (R ⧸ J) :=
      isNoetherianRing_of_surjective R (R ⧸ J) (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    let mQ : Ideal (R ⧸ J) := Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal R)
    have hmQ_ne_top : mQ ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one] at htop
      rcases (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J)
        Ideal.Quotient.mk_surjective).mp htop with ⟨u, hu, hu1⟩
      have hsub : 1 - u ∈ J := Ideal.Quotient.eq.mp hu1.symm
      have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        have hle : J ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hJ
        simpa using add_mem (hle hsub) hu
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hkrull : (⨅ k : ℕ, mQ ^ k) = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing mQ hmQ_ne_top
    intro x hx
    rw [Ideal.mem_iInf] at hx
    have hxQ : Ideal.Quotient.mk J x ∈ ⨅ k : ℕ, mQ ^ k := by
      rw [Ideal.mem_iInf]
      intro k
      have hxk := hx k
      rw [Submodule.mem_sup] at hxk
      rcases hxk with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hb
    rw [hkrull, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hxQ
    exact hxQ

/-- Every ideal of `DenjoyCarlemanGerm M d` is closed whenever `DenjoyCarlemanGerm M d` is
Noetherian (`cor:nonnoetherian` prerequisite). -/
theorem IsClosedIdeal.of_isNoetherianRing [IsNoetherianRing (DenjoyCarlemanGerm M d)]
    (I : Ideal (DenjoyCarlemanGerm M d)) : IsClosedIdeal I :=
  iInf_sup_pow_maximalIdeal_eq_of_isNoetherianLocalRing I

/-- **Characterization of closed ideals via formal Taylor extension (`rem:ClosedIdealsDef`)**:
under `IsDiffStable M`, an ideal `I` of `DenjoyCarlemanGerm M d` is `𝔪`-adically closed if and only
if `I = (I · B_d) ∩ A_{M, d}`, i.e.,
`Ideal.comap formalTaylorHom (Ideal.map formalTaylorHom I) = I`. -/
theorem isClosedIdeal_iff_comap_map (hD : IsDiffStable M)
    (I : Ideal (DenjoyCarlemanGerm M d)) :
    IsClosedIdeal I ↔ Ideal.comap formalTaylorHom (Ideal.map formalTaylorHom I) = I := by
  let T := formalTaylorHom (M := M) (d := d)
  let m := IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d)
  constructor
  · intro hI
    refine le_antisymm ?_ Ideal.le_comap_map
    intro u hu
    rw [Ideal.mem_comap] at hu
    refine hI.mem_of_forall_mem_sup_pow fun k ↦ ?_
    have hmem_span : T u ∈ Submodule.span (MvPowerSeries (Fin d) ℝ) (T '' (I : Set _)) := hu
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem_span
    rcases hmem_span with ⟨l, hl_supp, hl_eq⟩
    let approx : DenjoyCarlemanGerm M d :=
      l.sum fun g P ↦ mvPolynomialToGerm (MvPowerSeries.truncTotal k P) * g
    have happrox_mem : approx ∈ I := by
      dsimp only [approx, Finsupp.sum]
      refine Ideal.sum_mem _ fun g hg ↦ ?_
      exact Ideal.mul_mem_left _ _ (hl_supp hg)
    have hdiff_mem : u - approx ∈ m ^ k := by
      rw [mem_pow_maximalIdeal_iff_formalTaylorHom hD, mem_pow_maximalIdeal_mvPowerSeries_iff]
      intro α hα
      have hT_eq : T u = l.sum fun g P ↦ P * T g := by
        simpa [Finsupp.linearCombination_apply, smul_eq_mul] using hl_eq.symm
      have hT_approx : T approx =
          l.sum fun g P ↦ (MvPowerSeries.truncTotal k P : MvPowerSeries (Fin d) ℝ) * T g := by
        simp only [approx, Finsupp.sum, map_sum, map_mul, T, formalTaylorHom_mvPolynomialToGerm]
      change MvPowerSeries.coeff α (T (u - approx)) = 0
      rw [map_sub, hT_eq, hT_approx, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib, map_sum]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rw [← sub_mul]
      classical
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hdeg1 : p.1.degree < k := by
        have hdeg_add : p.1.degree + p.2.degree = α.degree := by rw [← hp, map_add]
        omega
      rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hdeg1, sub_self,
        zero_mul]
    have hsum : u = approx + (u - approx) := by ring
    rw [hsum]
    exact Submodule.add_mem_sup happrox_mem hdiff_mem
  · intro hcomap
    rw [isClosedIdeal_iff]
    refine le_antisymm ?_ (le_iInf fun _ ↦ le_sup_left)
    intro u hu
    rw [← hcomap, Ideal.mem_comap,
      ← iInf_sup_pow_maximalIdeal_eq_of_isNoetherianLocalRing (Ideal.map T I), Ideal.mem_iInf]
    intro k
    have huk := (Ideal.mem_iInf.mp hu) k
    rw [Submodule.mem_sup] at huk ⊢
    rcases huk with ⟨a, ha, b, hb, rfl⟩
    exact ⟨T a, Ideal.mem_map_of_mem T ha, T b,
      (mem_pow_maximalIdeal_iff_formalTaylorHom hD).mp hb, (map_add T a b).symm⟩

/-- Sequential convergence in the Denjoy–Carleman / Silva inductive-limit topology at `0`:
there exist an open neighborhood `U` of `0`, a compact neighborhood `K ∈ 𝓝 0` (`K ⊆ U`), `B > 0`,
and `C^M(U)` representatives `g n` of `u n` and `h` of `w` with finite `‖·‖_{M, B, K}` bounds
such that `‖g n - h‖_{M, B, K} → 0` as `n → ∞`. -/
def IsDenjoyCarlemanSeqTendsto (u : ℕ → DenjoyCarlemanGerm M d)
    (w : DenjoyCarlemanGerm M d) : Prop :=
  ∃ (U K : Set (Fin d → ℝ)) (B : ℝ) (g : ℕ → (Fin d → ℝ) → ℝ) (h : (Fin d → ℝ) → ℝ),
    IsOpen U ∧ K ∈ 𝓝 (0 : Fin d → ℝ) ∧ IsCompact K ∧ K ⊆ U ∧ 0 < B ∧
    (∀ n, IsDenjoyCarlemanOn M U (g n) ∧
      (g n : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = (u n : Germ (𝓝 (0 : Fin d → ℝ)) ℝ)) ∧
    (IsDenjoyCarlemanOn M U h ∧
      (h : Germ (𝓝 (0 : Fin d → ℝ)) ℝ) = (w : Germ (𝓝 (0 : Fin d → ℝ)) ℝ)) ∧
    (∀ n, ∃ A, HasDenjoyCarlemanBoundsOn M K (g n - h) A B) ∧
    Tendsto (fun n ↦ denjoyCarlemanNorm M B K (g n - h)) atTop (𝓝 0)

/-- Sequential Denjoy–Carleman convergence implies termwise convergence of all partial derivatives
at `0`. -/
theorem IsDenjoyCarlemanSeqTendsto.tendsto_evalDeriv
    {u : ℕ → DenjoyCarlemanGerm M d} {w : DenjoyCarlemanGerm M d}
    (hu : IsDenjoyCarlemanSeqTendsto u w) (α : MultiIndex d) :
    Tendsto (fun n ↦ evalDeriv α (u n)) atTop (𝓝 (evalDeriv α w)) := by
  rcases hu with ⟨U, K, B, g, h, hU, hK_nhds, _, hKU, hB, hg, ⟨hh, hgw⟩, hbdd, htend⟩
  have h0K : (0 : Fin d → ℝ) ∈ K := mem_of_mem_nhds hK_nhds
  have h0U : (0 : Fin d → ℝ) ∈ U := hKU h0K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree
  have hzero : Tendsto (fun n ↦ denjoyCarlemanNorm M B K (g n - h) * C) atTop (𝓝 0) := by
    simpa using htend.mul_const C
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  obtain ⟨hgn, hgun⟩ := hg n
  obtain ⟨A, hAn⟩ := hbdd n
  have hun_eq : u n = ofIsDenjoyCarlemanAt (g n) (hgn.isDenjoyCarlemanAt hU h0U) :=
    DenjoyCarlemanGerm.ext hgun.symm
  have hw_eq : w = ofIsDenjoyCarlemanAt h (hh.isDenjoyCarlemanAt hU h0U) :=
    DenjoyCarlemanGerm.ext hgw.symm
  have hsub_pd : partialDerivVec ℝ α (g n - h) 0 =
      partialDerivVec ℝ α (g n) 0 - partialDerivVec ℝ α h 0 := by
    have hadd := partialDerivVec_add (α := α) (f := g n - h) (g := h) (x := 0)
      (((hgn.1.contDiffAt (hU.mem_nhds h0U)).sub
        (hh.1.contDiffAt (hU.mem_nhds h0U))).of_le (by norm_cast; exact le_top))
      ((hh.1.contDiffAt (hU.mem_nhds h0U)).of_le (by norm_cast; exact le_top))
    rw [sub_add_cancel] at hadd
    linarith
  rw [hun_eq, hw_eq, evalDeriv_ofIsDenjoyCarlemanAt, evalDeriv_ofIsDenjoyCarlemanAt,
    Real.norm_eq_abs, ← hsub_pd]
  have hle := abs_partialDerivVec_le_denjoyCarlemanNorm Fact.out hAn α h0K
  linarith [show denjoyCarlemanNorm M B K (g n - h) * C =
    denjoyCarlemanNorm M B K (g n - h) * B ^ α.degree * (α.degree.factorial : ℝ) * M α.degree
    by dsimp [C]; ring]

private lemma eq_zero_of_tendsto_coord_sum {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] {e : ι → V} {c : ℕ → ι → ℝ} {c₀ : ι → ℝ}
    (htend : ∀ i, Tendsto (fun n ↦ c n i) atTop (𝓝 (c₀ i)))
    (hzero : ∀ n, ∑ i, c n i • e i = 0) :
    ∑ i, c₀ i • e i = 0 := by
  let L : (ι → ℝ) →ₗ[ℝ] V :=
    { toFun x := ∑ i, x i • e i
      map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' r x := by simp [mul_smul, Finset.smul_sum] }
  let W := LinearMap.range L
  let b := Module.finBasis ℝ W
  let L' : (ι → ℝ) →ₗ[ℝ] W := L.rangeRestrict
  have hL'_c₀ : L' c₀ = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext j
    let f : (ι → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply j).comp (b.repr.toLinearMap.comp L')
    have hcont : Continuous f := f.continuous_of_finiteDimensional
    have hlim : Tendsto (fun n ↦ f (c n)) atTop (𝓝 (f c₀)) :=
      (hcont.tendsto c₀).comp (tendsto_pi_nhds.mpr htend)
    have h0n : ∀ n, f (c n) = 0 := fun n ↦ by
      have hcn : L' (c n) = 0 := Subtype.ext (hzero n)
      simp [f, hcn]
    simp only [h0n, tendsto_const_nhds_iff] at hlim
    exact hlim.symm
  exact congr_arg Subtype.val hL'_c₀

/-- **Sequential closedness in the Silva topology (`rem:Silva`)**: under `IsDiffStable M`, every
`𝔪`-adically closed ideal `I` of `DenjoyCarlemanGerm M d` is sequentially closed under
`IsDenjoyCarlemanSeqTendsto`. -/
theorem IsClosedIdeal.mem_of_isDenjoyCarlemanSeqTendsto (hD : IsDiffStable M)
    {I : Ideal (DenjoyCarlemanGerm M d)} (hI : IsClosedIdeal I)
    {u : ℕ → DenjoyCarlemanGerm M d} {w : DenjoyCarlemanGerm M d}
    (hu_mem : ∀ n, u n ∈ I) (htend : IsDenjoyCarlemanSeqTendsto u w) :
    w ∈ I := by
  refine hI.mem_of_forall_mem_sup_pow fun k ↦ ?_
  let J : Ideal (DenjoyCarlemanGerm M d) :=
    I ⊔ IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d) ^ k
  let Q : DenjoyCarlemanGerm M d →ₗ[ℝ] DenjoyCarlemanGerm M d ⧸ J :=
    { toFun v := Ideal.Quotient.mk J v
      map_add' := map_add _
      map_smul' r v := by
        rw [Algebra.smul_def, map_mul]
        rfl }
  let S : Finset (Fin d →₀ ℕ) := (Finsupp.finite_of_degree_lt k).toFinset
  let mono : S → DenjoyCarlemanGerm M d ⧸ J :=
    fun m ↦ Q (mvPolynomialToGerm (MvPolynomial.monomial m.1 1))
  have hQ_trunc : ∀ v : DenjoyCarlemanGerm M d,
      Q v = ∑ m : S,
        (((MultiIndex.factorial (Finsupp.equivFunOnFinite m.1) : ℝ))⁻¹ *
          evalDeriv (Finsupp.equivFunOnFinite m.1) v) • mono m := by
    intro v
    have hsub : v - mvPolynomialToGerm (MvPowerSeries.truncTotal k (formalTaylorHom v)) ∈ J :=
      Submodule.mem_sup_right (sub_mvPolynomialToGerm_truncTotal_mem_pow_maximalIdeal hD k v)
    have hv_eq : Q v = Q (mvPolynomialToGerm (MvPowerSeries.truncTotal k (formalTaylorHom v))) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hsub)
    rw [hv_eq]
    have htrunc : MvPowerSeries.truncTotal k (formalTaylorHom v) =
        ∑ m ∈ S, MvPolynomial.monomial m (MvPowerSeries.coeff m (formalTaylorHom v)) := rfl
    rw [htrunc, map_sum, map_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmon : MvPolynomial.monomial m.1 (MvPowerSeries.coeff m.1 (formalTaylorHom v)) =
        MvPowerSeries.coeff m.1 (formalTaylorHom v) • MvPolynomial.monomial m.1 (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, AlgHom.map_smul_of_tower, LinearMap.map_smul, coeff_formalTaylorHom]
  have hQ_un : ∀ n, Q (u n) = 0 := fun n ↦
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Submodule.mem_sup_left (hu_mem n))
  have hcoord_tend : ∀ m : S,
      Tendsto (fun n ↦ ((MultiIndex.factorial (Finsupp.equivFunOnFinite m.1) : ℝ))⁻¹ *
          evalDeriv (Finsupp.equivFunOnFinite m.1) (u n))
        atTop
        (𝓝 (((MultiIndex.factorial (Finsupp.equivFunOnFinite m.1) : ℝ))⁻¹ *
          evalDeriv (Finsupp.equivFunOnFinite m.1) w)) :=
    fun m ↦ (htend.tendsto_evalDeriv (Finsupp.equivFunOnFinite m.1)).const_mul _
  have hQw : Q w = 0 := by
    rw [hQ_trunc w]
    exact eq_zero_of_tendsto_coord_sum hcoord_tend fun n ↦ by
      rw [← hQ_trunc (u n), hQ_un n]
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hQw

/-! ### Non-vacuity and separation witnesses -/

/-- The maximal ideal of `DenjoyCarlemanGerm M d` is `𝔪`-adically closed. -/
theorem isClosedIdeal_maximalIdeal :
    IsClosedIdeal (IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M d)) := by
  rw [isClosedIdeal_iff]
  refine le_antisymm ?_ (le_iInf fun _ ↦ le_sup_left)
  refine (iInf_le _ 1).trans ?_
  rw [pow_one, sup_idem]

/-- Under `IsDiffStable M` and `IsQuasianalyticWeight M`, the zero ideal `(⊥)` is closed. -/
theorem isClosedIdeal_bot (hD : IsDiffStable M) (hqa : IsQuasianalyticWeight M) :
    IsClosedIdeal (⊥ : Ideal (DenjoyCarlemanGerm M d)) := by
  rw [isClosedIdeal_iff]
  simp only [bot_sup_eq]
  exact iInf_pow_maximalIdeal_eq_bot hD hqa

/-- Witness on `ℝ^(d + 1)`: `coordGerm 0` belongs to `maximalIdeal` but not to `maximalIdeal ^ 2`,
confirming nontriviality of the jet filtration and `coordGerm 0 ≠ 0`. -/
theorem coordGerm_mem_maximalIdeal_and_notMem_sq (d : ℕ) :
    (coordGerm (0 : Fin (d + 1)) : DenjoyCarlemanGerm M (d + 1)) ∈
        IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M (d + 1)) ∧
      (coordGerm (0 : Fin (d + 1)) : DenjoyCarlemanGerm M (d + 1)) ∉
        IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M (d + 1)) ^ 2 := by
  refine ⟨coordGerm_mem_maximalIdeal 0, fun hsq ↦ ?_⟩
  have hT : formalTaylorHom (coordGerm (0 : Fin (d + 1)) : DenjoyCarlemanGerm M (d + 1)) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin (d + 1)) ℝ) ^ 2 := by
    have hm : formalTaylorHom (coordGerm 0) ∈
        Ideal.map formalTaylorHom (IsLocalRing.maximalIdeal (DenjoyCarlemanGerm M (d + 1)) ^ 2) :=
      Ideal.mem_map_of_mem _ hsq
    rw [Ideal.map_pow] at hm
    exact ideal_pow_mono map_maximalIdeal_formalTaylorHom_le 2 hm
  rw [formalTaylorHom_coordGerm, mem_pow_maximalIdeal_mvPowerSeries_iff] at hT
  have hc := hT (Finsupp.single 0 1) (by rw [Finsupp.degree_single]; omega)
  simp at hc

end ClosedIdealsAndSilva

end

end Ultradifferentiable
