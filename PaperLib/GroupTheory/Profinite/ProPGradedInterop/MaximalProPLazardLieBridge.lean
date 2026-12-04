module

public import PaperLib.GroupTheory.Commutator.GradedLie
public import PaperLib.GroupTheory.Commutator.RestrictedLowerCentral
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Free.ProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Rank

import PaperLib.GroupTheory.Commutator.HallPetrescu
import PaperLib.GroupTheory.Profinite.AdicFiltration
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.GroupTheory.PLowerCentralSeries
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.LowerCentralSeries
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.Free.Basic
import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basis
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries

/-!
# Maximal Pro-$p$ Quotients, Graded Lower $p$-Central Series, and Lazard–Zassenhaus Lie Bridges

Establishes the interoperability bridge across four constructions under standard Lean axioms:
maximal pro-$p$ adjunction & free pro-$p$ universal property, Frattini quotients & Burnside's
basis theorem, graded lower $p$-central Lie rings, Zassenhaus's restricted lower $p$-central
filtration with Jennings–Lazard $p$-power axioms, and concrete non-vacuity/sharpness witnesses.
-/

public section

open Subgroup DirectSum
open scoped commutatorElement

namespace GroupTheory.SchreierProPInterop

universe u v w

/-! ### Section 1: Left-Adjointness of Maximal Pro-$p$ Quotients and Free Pro-$p$ Groups -/

section MaximalProPAdjunction

/-- Continuous quotient homomorphism `G →ₜ* TauCeti.maximalProPQuotient p G`. -/
def maximalProPQuotientMkCont (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    G →ₜ* TauCeti.maximalProPQuotient p G :=
  ⟨TauCeti.maximalProPQuotient.mk p G, TauCeti.maximalProPQuotient.continuous_mk p G⟩

@[simp]
theorem maximalProPQuotientMkCont_apply (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    (x : G) : maximalProPQuotientMkCont p G x = TauCeti.maximalProPQuotient.mk p G x := by
  rw [maximalProPQuotientMkCont]; rfl

/-- Surjectivity of `maximalProPQuotientMkCont`. -/
theorem maximalProPQuotientMkCont_surjective (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    Function.Surjective (maximalProPQuotientMkCont p G) :=
  TauCeti.maximalProPQuotient.mk_surjective p G

section MapCont

variable {G : Type u} {H : Type v} {K : Type w}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]

/-- Functorial action of `TauCeti.maximalProPQuotient` on continuous group homomorphisms. -/
def maximalProPQuotientMapCont (p : ℕ) (f : G →ₜ* H) :
    TauCeti.maximalProPQuotient p G →ₜ* TauCeti.maximalProPQuotient p H :=
  ⟨TauCeti.maximalProPQuotient.map (p := p) f.toMonoidHom f.continuous,
    TauCeti.maximalProPQuotient.continuous_map (p := p) f.toMonoidHom f.continuous⟩

@[simp]
theorem maximalProPQuotientMapCont_mk (p : ℕ) (f : G →ₜ* H) (x : G) :
    maximalProPQuotientMapCont p f (x : TauCeti.maximalProPQuotient p G) =
      (f x : TauCeti.maximalProPQuotient p H) :=
  TauCeti.maximalProPQuotient.map_mk (p := p) f.toMonoidHom f.continuous x

@[simp]
theorem maximalProPQuotientMapCont_comp (p : ℕ) (g : H →ₜ* K) (f : G →ₜ* H) :
    maximalProPQuotientMapCont p (g.comp f) =
      (maximalProPQuotientMapCont p g).comp (maximalProPQuotientMapCont p f) := by
  ext x; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  change maximalProPQuotientMapCont p (g.comp f) (a : TauCeti.maximalProPQuotient p G) =
    maximalProPQuotientMapCont p g
      (maximalProPQuotientMapCont p f (a : TauCeti.maximalProPQuotient p G))
  rw [maximalProPQuotientMapCont_mk, maximalProPQuotientMapCont_mk, maximalProPQuotientMapCont_mk]
  rfl

end MapCont

@[simp]
theorem maximalProPQuotientMapCont_id (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    maximalProPQuotientMapCont p (ContinuousMonoidHom.id G) =
      ContinuousMonoidHom.id (TauCeti.maximalProPQuotient p G) := by
  ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact maximalProPQuotientMapCont_mk p (ContinuousMonoidHom.id G) g

section AdjointBijection

variable {p : ℕ} {G : Type u} {P : Type v} [Group G] [TopologicalSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

/-- Left-adjunction bijection `(maximalProPQuotient p G →ₜ* P) ≃ (G →ₜ* P)`. -/
def maximalProPQuotientHomEquiv (hP : TauCeti.IsProP p P) :
    (TauCeti.maximalProPQuotient p G →ₜ* P) ≃ (G →ₜ* P) where
  toFun ψ := ψ.comp (maximalProPQuotientMkCont p G)
  invFun f :=
    ⟨TauCeti.maximalProPQuotient.lift hP f.toMonoidHom f.continuous,
      TauCeti.maximalProPQuotient.continuous_lift hP f.toMonoidHom f.continuous⟩
  left_inv ψ := by
    ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact TauCeti.maximalProPQuotient.lift_mk hP _ _ g
  right_inv f := ContinuousMonoidHom.ext fun x ↦
    TauCeti.maximalProPQuotient.lift_mk hP f.toMonoidHom f.continuous x

@[simp]
theorem maximalProPQuotientHomEquiv_apply (hP : TauCeti.IsProP p P)
    (ψ : TauCeti.maximalProPQuotient p G →ₜ* P) :
    maximalProPQuotientHomEquiv hP ψ = ψ.comp (maximalProPQuotientMkCont p G) := by
  rw [maximalProPQuotientHomEquiv]; rfl

@[simp]
theorem maximalProPQuotientHomEquiv_symm_mk (hP : TauCeti.IsProP p P) (f : G →ₜ* P) (x : G) :
    (maximalProPQuotientHomEquiv hP).symm f (x : TauCeti.maximalProPQuotient p G) = f x :=
  TauCeti.maximalProPQuotient.lift_mk hP f.toMonoidHom f.continuous x

/-- Naturality of `maximalProPQuotientHomEquiv` in the source topological group. -/
theorem maximalProPQuotientHomEquiv_natural_left {G' : Type w} [Group G'] [TopologicalSpace G']
    (hP : TauCeti.IsProP p P) (u : G' →ₜ* G) (f : G →ₜ* P) :
    ((maximalProPQuotientHomEquiv hP).symm f).comp (maximalProPQuotientMapCont p u) =
      (maximalProPQuotientHomEquiv hP).symm (f.comp u) := by
  ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change (maximalProPQuotientHomEquiv hP).symm f
      (maximalProPQuotientMapCont p u (g : TauCeti.maximalProPQuotient p G')) =
    (maximalProPQuotientHomEquiv hP).symm (f.comp u) (g : TauCeti.maximalProPQuotient p G')
  rw [maximalProPQuotientMapCont_mk, maximalProPQuotientHomEquiv_symm_mk,
    maximalProPQuotientHomEquiv_symm_mk]; rfl

/-- Naturality of `maximalProPQuotientHomEquiv` in the pro-$p$ target group. -/
theorem maximalProPQuotientHomEquiv_natural_right {Q : Type w} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    (hP : TauCeti.IsProP p P) (hQ : TauCeti.IsProP p Q) (v : P →ₜ* Q) (f : G →ₜ* P) :
    v.comp ((maximalProPQuotientHomEquiv hP).symm f) =
      (maximalProPQuotientHomEquiv hQ).symm (v.comp f) := by
  ext x; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact (congrArg v (maximalProPQuotientHomEquiv_symm_mk hP f g)).trans
    (maximalProPQuotientHomEquiv_symm_mk hQ (v.comp f) g).symm

end AdjointBijection

/-- Idempotence of the maximal pro-$p$ quotient on profinite pro-$p$ groups. -/
def maximalProPQuotientEquivOfIsProP {p : ℕ} {P : Type u} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : TauCeti.IsProP p P) : TauCeti.maximalProPQuotient p P ≃ₜ* P :=
  TauCeti.maximalProPQuotient.equivOfIsProP hP

@[simp]
theorem maximalProPQuotientEquivOfIsProP_mk {p : ℕ} {P : Type u} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : TauCeti.IsProP p P) (x : P) :
    maximalProPQuotientEquivOfIsProP hP (x : TauCeti.maximalProPQuotient p P) = x :=
  TauCeti.maximalProPQuotient.equivOfIsProP_mk hP x

section FreeProPUniversal

variable {p : ℕ} {X P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

/-- Universal-property bijection `(TauCeti.freeProP p X →ₜ* P) ≃ (X → P)`. -/
noncomputable def freeProPHomEquiv (hP : TauCeti.IsProP p P) :
    (TauCeti.freeProP p X →ₜ* P) ≃ (X → P) where
  toFun φ x := φ (TauCeti.freeProP.of x)
  invFun f := TauCeti.freeProP.lift hP f
  left_inv _φ := TauCeti.freeProP.hom_ext fun x ↦ TauCeti.freeProP.lift_of hP _ x
  right_inv f := funext fun x ↦ TauCeti.freeProP.lift_of hP f x

@[simp]
theorem freeProPHomEquiv_apply (hP : TauCeti.IsProP p P) (φ : TauCeti.freeProP p X →ₜ* P)
    (x : X) : freeProPHomEquiv hP φ x = φ (TauCeti.freeProP.of x) := by
  rw [freeProPHomEquiv]; rfl

@[simp]
theorem freeProPHomEquiv_symm_apply (hP : TauCeti.IsProP p P) (f : X → P) :
    (freeProPHomEquiv hP).symm f = TauCeti.freeProP.lift hP f := by
  rw [freeProPHomEquiv]; rfl

/-- **Universal property of the free pro-$p$ group via the maximal pro-$p$ quotient adjunction.** -/
theorem freeProP_universalProperty_maximalProP (hP : TauCeti.IsProP p P) (f : X → P) :
    (∃! φ : TauCeti.freeProP p X →ₜ* P, ∀ x : X, φ (TauCeti.freeProP.of x) = f x) ∧
      TauCeti.freeProP.lift hP f =
        (maximalProPQuotientHomEquiv hP).symm (TauCeti.freeProfiniteGroup.lift f) ∧
      (TauCeti.freeProP.lift hP f).comp (TauCeti.freeProP.fromFreeProfiniteGroup p X) =
        TauCeti.freeProfiniteGroup.lift f := by
  refine ⟨TauCeti.freeProP.existsUnique_lift hP f, (maximalProPQuotientHomEquiv hP).injective ?_,
    TauCeti.freeProP.lift_comp_fromFreeProfiniteGroup hP f⟩
  rw [Equiv.apply_symm_apply]
  exact ContinuousMonoidHom.ext fun y ↦ TauCeti.freeProP.lift_fromFreeProfiniteGroup hP f y

end FreeProPUniversal

end MaximalProPAdjunction

/-! ### Section 2: Frattini Quotient and Burnside Basis Characterization -/

section FrattiniBurnside

/-- Every open normal subgroup of index $p$ has a $p$-group quotient, so
`TauCeti.proPKernel p G ≤ TauCeti.proPFrattini p G`. -/
theorem proPKernel_le_proPFrattini {p : ℕ} (G : Type u)
    [Group G] [TopologicalSpace G] :
    TauCeti.proPKernel p G ≤ TauCeti.proPFrattini p G := fun _ hx ↦ by
  rw [TauCeti.mem_proPFrattini_iff]; intro U hU
  exact TauCeti.mem_proPKernel_iff.mp hx U
    (IsPGroup.of_card (n := 1) (by rw [pow_one, ← Subgroup.index_eq_card, hU]))

section ProfiniteFrattini

variable {p : ℕ} [Fact p.Prime] (G : Type u) [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Pulling back the pro-$p$ Frattini subgroup along `maximalProPQuotient.mk` recovers
`TauCeti.proPFrattini p G`. -/
theorem comap_maximalProPQuotient_proPFrattini :
    (TauCeti.proPFrattini p (TauCeti.maximalProPQuotient p G)).comap
        (TauCeti.maximalProPQuotient.mk p G) =
      TauCeti.proPFrattini p G := by
  rw [TauCeti.comap_proPFrattini_eq_of_surjective Fact.out _
    (TauCeti.maximalProPQuotient.continuous_mk p G)
    (TauCeti.maximalProPQuotient.mk_surjective p G), QuotientGroup.ker_mk', sup_eq_left]
  exact proPKernel_le_proPFrattini G

/-- Canonical group isomorphism between the pro-$p$ Frattini quotients of `G` and
`TauCeti.maximalProPQuotient p G`. -/
noncomputable def maximalProPQuotientFrattiniMulEquiv :
    G ⧸ TauCeti.proPFrattini p G ≃*
      TauCeti.maximalProPQuotient p G ⧸
        TauCeti.proPFrattini p (TauCeti.maximalProPQuotient p G) :=
  let φ : G →* TauCeti.maximalProPQuotient p G ⧸
      TauCeti.proPFrattini p (TauCeti.maximalProPQuotient p G) :=
    (QuotientGroup.mk' _).comp (TauCeti.maximalProPQuotient.mk p G)
  have hker : TauCeti.proPFrattini p G = φ.ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact (comap_maximalProPQuotient_proPFrattini (p := p) G).symm
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective _).comp (TauCeti.maximalProPQuotient.mk_surjective p G)))

@[simp]
theorem maximalProPQuotientFrattiniMulEquiv_mk (g : G) :
    maximalProPQuotientFrattiniMulEquiv (p := p) G (g : G ⧸ TauCeti.proPFrattini p G) =
      ((TauCeti.maximalProPQuotient.mk p G g) :
        TauCeti.maximalProPQuotient p G ⧸
          TauCeti.proPFrattini p (TauCeti.maximalProPQuotient p G)) := by
  rw [maximalProPQuotientFrattiniMulEquiv]; rfl

/-- Topological group isomorphism between the pro-$p$ Frattini quotients of `G` and
`TauCeti.maximalProPQuotient p G`. -/
noncomputable def maximalProPQuotientFrattiniContinuousMulEquiv :
    G ⧸ TauCeti.proPFrattini p G ≃ₜ*
      TauCeti.maximalProPQuotient p G ⧸
        TauCeti.proPFrattini p (TauCeti.maximalProPQuotient p G) :=
  let e := maximalProPQuotientFrattiniMulEquiv (p := p) G
  have hcont : Continuous e :=
    (QuotientGroup.isQuotientMap_mk (TauCeti.proPFrattini p G)).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (TauCeti.maximalProPQuotient.continuous_mk p G))
  { toMulEquiv := e, continuous_toFun := hcont
    continuous_invFun := (hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun }

/-- Canonical $\mathbb{F}_p$-linear equivalence between the additive Frattini quotients of `G`
and `TauCeti.maximalProPQuotient p G`. -/
noncomputable def maximalProPQuotientFrattiniLinearEquiv :
    Additive (G ⧸ TauCeti.proPFrattini p G) ≃ₗ[ZMod p]
      Additive (TauCeti.maximalProPQuotient p G ⧸
        TauCeti.proPFrattini p (TauCeti.maximalProPQuotient p G)) :=
  let eAdd := (maximalProPQuotientFrattiniMulEquiv (p := p) G).toAdditive
  { eAdd with
    map_smul' := fun c x ↦ by
      rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod p), RingHom.id_apply,
        Nat.cast_smul_eq_nsmul (ZMod p)]; exact map_nsmul eAdd c.val x }

@[simp]
theorem maximalProPQuotientFrattiniLinearEquiv_mk (g : G) :
    maximalProPQuotientFrattiniLinearEquiv (p := p) G
        (Additive.ofMul (g : G ⧸ TauCeti.proPFrattini p G)) =
      Additive.ofMul
        ((TauCeti.maximalProPQuotient.mk p G g) :
          TauCeti.maximalProPQuotient p G ⧸
            TauCeti.proPFrattini p (TauCeti.maximalProPQuotient p G)) := by
  rw [maximalProPQuotientFrattiniLinearEquiv]
  exact congrArg Additive.ofMul (maximalProPQuotientFrattiniMulEquiv_mk (p := p) G g)

/-- For prime $p$ and profinite `G`, `proPFrattini p G = pLowerCentralSeries p G 1`. -/
theorem proPFrattini_eq_pLowerCentralSeries_one :
    TauCeti.proPFrattini p G = TauCeti.pLowerCentralSeries p G 1 :=
  (TauCeti.pLowerCentralSeries_one_eq_proPFrattini (p := p) (G := G) Fact.out).symm

/-- **Elementary abelian structure of the Frattini quotient of the maximal pro-$p$ quotient.** -/
theorem maximalProP_frattiniQuotient_elementaryAbelian :
    let Q := TauCeti.maximalProPQuotient p G
    (TauCeti.proPFrattini p Q =
        (Subgroup.closure (Set.range fun g : Q ↦ g ^ p) ⊔ _root_.commutator Q).topologicalClosure ∧
      TauCeti.proPFrattini p Q = TauCeti.pLowerCentralSeries p Q 1) ∧
      IsMulCommutative (Q ⧸ TauCeti.proPFrattini p Q) ∧
      Monoid.exponent (Q ⧸ TauCeti.proPFrattini p Q) ∣ p ∧
      IsPGroup p (Q ⧸ TauCeti.proPFrattini p Q) ∧
      Nonempty (Additive (G ⧸ TauCeti.proPFrattini p G) ≃ₗ[ZMod p]
        Additive (Q ⧸ TauCeti.proPFrattini p Q)) := by
  intro Q; have hp : p.Prime := Fact.out
  have hexp := TauCeti.exponent_quotient_proPFrattini_dvd (p := p) (G := Q)
  exact ⟨⟨TauCeti.proPFrattini_eq_topologicalClosure hp, proPFrattini_eq_pLowerCentralSeries_one Q⟩,
    TauCeti.isMulCommutative_quotient_proPFrattini hp, hexp,
    fun x ↦ ⟨1, by rw [pow_one]; exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp) x⟩,
    ⟨maximalProPQuotientFrattiniLinearEquiv (p := p) G⟩⟩

variable {G}

/-- **Burnside basis criterion for arbitrary pro-$p$ groups.** -/
theorem burnsideBasis_topologicallyGenerates_iff (hG : TauCeti.IsProP p G) (s : Set G) :
    (Subgroup.closure s).topologicalClosure = ⊤ ↔
      (Submodule.span (ZMod p)
        ((fun g ↦ Additive.ofMul (QuotientGroup.mk' (TauCeti.proPFrattini p G) g)) '' s)
        ).toAddSubgroup.topologicalClosure = ⊤ :=
  TauCeti.topologicallyGenerates_iff_frattiniQuotient_span_topologicalClosure_eq_top hG s

/-- **Finite-quotient Burnside basis criterion.** -/
theorem burnsideBasis_topologicallyGenerates_iff_span_eq_top
    [Finite (G ⧸ TauCeti.proPFrattini p G)] (hG : TauCeti.IsProP p G) (s : Set G) :
    (Subgroup.closure s).topologicalClosure = ⊤ ↔
      Submodule.span (ZMod p)
        ((fun g ↦ Additive.ofMul (QuotientGroup.mk' (TauCeti.proPFrattini p G) g)) '' s) = ⊤ :=
  TauCeti.topologicallyGenerates_iff_frattiniQuotient_span_eq_top hG s

/-- Minimal topological generator count equals $\dim_{\mathbb{F}_p}(G / \Phi_p(G))$. -/
theorem burnsideBasis_topologicalGeneratorRankNat_eq_finrank (hG : TauCeti.IsProP p G)
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated G) :
    TauCeti.topologicalGeneratorRankNat G hfg =
      Module.finrank (ZMod p) (Additive (G ⧸ TauCeti.proPFrattini p G)) :=
  hG.topologicalGeneratorRankNat_eq_finrank_quotient_proPFrattini hfg

/-- **Burnside basis transfer to the maximal pro-$p$ quotient.** -/
theorem burnsideBasis_maximalProPQuotient_iff (s : Set G) :
    (Subgroup.closure (TauCeti.maximalProPQuotient.mk p G '' s)).topologicalClosure = ⊤ ↔
      (Submodule.span (ZMod p)
        ((fun g ↦ Additive.ofMul (QuotientGroup.mk' (TauCeti.proPFrattini p G) g)) '' s)
        ).toAddSubgroup.topologicalClosure = ⊤ := by
  let Q := TauCeti.maximalProPQuotient p G
  let e := maximalProPQuotientFrattiniContinuousMulEquiv (p := p) G
  let eLin := maximalProPQuotientFrattiniLinearEquiv (p := p) G
  rw [burnsideBasis_topologicallyGenerates_iff (p := p)
    (TauCeti.isProP_maximalProPQuotient (p := p) (G := G))]
  set t := (fun g ↦ Additive.ofMul (QuotientGroup.mk' (TauCeti.proPFrattini p G) g)) '' s
  have himg : ((fun q ↦ Additive.ofMul (QuotientGroup.mk' (TauCeti.proPFrattini p Q) q)) ''
      (TauCeti.maximalProPQuotient.mk p G '' s)) = eLin.toLinearMap '' t := by
    ext y; constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩,
        (maximalProPQuotientFrattiniLinearEquiv_mk (p := p) G g).symm⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, maximalProPQuotientFrattiniLinearEquiv_mk (p := p) G g⟩
  rw [himg, ← Submodule.map_span]
  let hh : Additive (G ⧸ TauCeti.proPFrattini p G) ≃ₜ Additive (Q ⧸ TauCeti.proPFrattini p Q) :=
    ⟨eLin.toEquiv, e.continuous_toFun, e.continuous_invFun⟩
  set S := Submodule.span (ZMod p) t
  have hcl : ((S.map eLin.toLinearMap).toAddSubgroup.topologicalClosure : Set _) =
      hh '' (S.toAddSubgroup.topologicalClosure : Set _) := by
    have hmap : ((S.map eLin.toLinearMap).toAddSubgroup : Set _) = hh '' (S : Set _) := by
      ext y; simp [hh, LinearEquiv.coe_coe]; rfl
    rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.topologicalClosure_coe, hmap,
      Submodule.coe_toAddSubgroup]; exact (hh.image_closure (S : Set _)).symm
  constructor
  · intro htop; ext x; simp only [AddSubgroup.mem_top, iff_true]
    have hx : hh x ∈ ((S.map eLin.toLinearMap).toAddSubgroup.topologicalClosure : Set _) := by
      rw [htop]; trivial
    rw [hcl] at hx; rcases hx with ⟨y, hy, hyx⟩; exact hh.injective hyx ▸ hy
  · intro htop; ext y; simp only [AddSubgroup.mem_top, iff_true]
    change y ∈ ((S.map eLin.toLinearMap).toAddSubgroup.topologicalClosure : Set _)
    rw [hcl]; exact ⟨hh.symm y, by rw [htop]; trivial, hh.apply_symm_apply y⟩

end ProfiniteFrattini
end FrattiniBurnside

/-! ### Section 3: Exact Graded-Abelian-Group and Lie Bracket Bridge -/

section GradedPieceBridge
section GradedGeneral

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `TauCeti.pLowerCentralSeries p G` is a strongly central filtration. -/
theorem isStronglyCentralFiltration_pLowerCentralSeries :
    PaperLib.Subgroup.IsStronglyCentralFiltration (TauCeti.pLowerCentralSeries p G) :=
  ⟨TauCeti.pLowerCentralSeries_zero p G, TauCeti.pLowerCentralSeries_antitone (p := p) (G := G),
    fun j k ↦ TauCeti.commutator_pLowerCentralSeries_le (p := p) (G := G) j k⟩

/-- Exact additive isomorphism `TauCeti.gradedPiece p G k ≃+ GradedPiece k`. -/
def gradedPieceEquiv (k : ℕ) :
    TauCeti.gradedPiece p G k ≃+
      (isStronglyCentralFiltration_pLowerCentralSeries p G).GradedPiece k :=
  let hF := isStronglyCentralFiltration_pLowerCentralSeries p G
  let toF : TauCeti.gradedPiece p G k → hF.GradedPiece k := fun u ↦ u
  have hmk : ∀ z : TauCeti.pLowerCentralSeries p G k,
      toF (TauCeti.gradedMk p G k z) = hF.gradedSymbol k z := fun z ↦ by
    change (TauCeti.gradedMk p G k z : hF.GradedPiece k) = hF.gradedSymbol k z
    rw [TauCeti.gradedMk_def, hF.gradedSymbol_def]
  { toFun := toF, invFun := fun u ↦ (u : TauCeti.gradedPiece p G k)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun u v ↦ by
      obtain ⟨x, rfl⟩ := TauCeti.gradedMk_surjective (p := p) (G := G) k u
      obtain ⟨y, rfl⟩ := TauCeti.gradedMk_surjective (p := p) (G := G) k v
      rw [← TauCeti.gradedMk_mul, hmk (x * y), hmk x, hmk y, hF.gradedSymbol_mul] }

@[simp]
theorem gradedPieceEquiv_gradedMk (k : ℕ) (x : TauCeti.pLowerCentralSeries p G k) :
    gradedPieceEquiv p G k (TauCeti.gradedMk p G k x) =
      (isStronglyCentralFiltration_pLowerCentralSeries p G).gradedSymbol k x := by
  rw [gradedPieceEquiv]
  change (TauCeti.gradedMk p G k x :
    (isStronglyCentralFiltration_pLowerCentralSeries p G).GradedPiece k) = _
  rw [TauCeti.gradedMk_def, PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_def]

@[simp]
theorem gradedPieceEquiv_symm_gradedSymbol (k : ℕ) (x : TauCeti.pLowerCentralSeries p G k) :
    (gradedPieceEquiv p G k).symm
        ((isStronglyCentralFiltration_pLowerCentralSeries p G).gradedSymbol k x) =
      TauCeti.gradedMk p G k x :=
  (gradedPieceEquiv p G k).symm_apply_eq.mpr (gradedPieceEquiv_gradedMk p G k x).symm

@[simp]
theorem gradedPieceEquiv_gradedCast {j k : ℕ} (h : j = k) (u : TauCeti.gradedPiece p G j) :
    gradedPieceEquiv p G k (TauCeti.gradedCast p G h u) =
      (isStronglyCentralFiltration_pLowerCentralSeries p G).gradedPieceCongr h
        (gradedPieceEquiv p G j u) := by
  obtain ⟨x, rfl⟩ := TauCeti.gradedMk_surjective (p := p) (G := G) j u
  rw [TauCeti.gradedCast_gradedMk, gradedPieceEquiv_gradedMk, gradedPieceEquiv_gradedMk,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceCongr_gradedSymbol]

/-- $\mathbb{Z}$-linear version of `gradedPieceEquiv`. -/
def gradedPieceLinearEquivInt (k : ℕ) :
    TauCeti.gradedPiece p G k ≃ₗ[ℤ]
      (isStronglyCentralFiltration_pLowerCentralSeries p G).GradedPiece k :=
  (gradedPieceEquiv p G k).toIntLinearEquiv

/-- Direct-sum additive isomorphism `(⨁ k, TauCeti.gradedPiece p G k) ≃+ AssociatedGraded`. -/
def associatedGradedAddEquiv :
    (⨁ k : ℕ, TauCeti.gradedPiece p G k) ≃+
      (isStronglyCentralFiltration_pLowerCentralSeries p G).AssociatedGraded :=
  let fwd := DirectSum.map fun k ↦ (gradedPieceEquiv p G k).toAddMonoidHom
  let bwd := DirectSum.map fun k ↦ (gradedPieceEquiv p G k).symm.toAddMonoidHom
  { toFun := fwd, invFun := bwd, map_add' := fwd.map_add
    left_inv := fun x ↦ DFunLike.congr_fun
      (by ext k u; simp [fwd, bwd, DirectSum.map_of] : bwd.comp fwd = AddMonoidHom.id _) x
    right_inv := fun y ↦ DFunLike.congr_fun
      (by ext k u; simp [fwd, bwd, DirectSum.map_of] : fwd.comp bwd = AddMonoidHom.id _) y }

@[simp]
theorem associatedGradedAddEquiv_of (k : ℕ) (u : TauCeti.gradedPiece p G k) :
    associatedGradedAddEquiv p G (DirectSum.of (TauCeti.gradedPiece p G) k u) =
      (isStronglyCentralFiltration_pLowerCentralSeries p G).gradedOf k
        (gradedPieceEquiv p G k u) := by
  rw [associatedGradedAddEquiv, PaperLib.Subgroup.IsStronglyCentralFiltration.gradedOf_def]
  exact DirectSum.map_of (fun m ↦ (gradedPieceEquiv p G m).toAddMonoidHom) k u

/-- `gradedPieceEquiv` intertwines `TauCeti.gradedBracket` with Lazard's `gradedBracketBilin`. -/
theorem gradedPieceEquiv_gradedBracket (j k : ℕ) (u : TauCeti.gradedPiece p G j)
    (v : TauCeti.gradedPiece p G k) :
    gradedPieceEquiv p G (j + k + 1) (TauCeti.gradedBracket p G j k u v) =
      (isStronglyCentralFiltration_pLowerCentralSeries p G).gradedBracketBilin j k
        (gradedPieceEquiv p G j u) (gradedPieceEquiv p G k v) := by
  obtain ⟨x, rfl⟩ := TauCeti.gradedMk_surjective (p := p) (G := G) j u
  obtain ⟨y, rfl⟩ := TauCeti.gradedMk_surjective (p := p) (G := G) k v
  rw [TauCeti.gradedBracket_gradedMk, gradedPieceEquiv_gradedMk, gradedPieceEquiv_gradedMk,
    gradedPieceEquiv_gradedMk,
      PaperLib.Subgroup.IsStronglyCentralFiltration.gradedBracketBilin_gradedSymbol]

/-- Hall–Witt Jacobi identity on `TauCeti.gradedPiece` transported to `AssociatedGraded`. -/
theorem gradedPieceEquiv_jacobi (i j k : ℕ) (x : TauCeti.gradedPiece p G i)
    (y : TauCeti.gradedPiece p G j) (z : TauCeti.gradedPiece p G k) :
    let hF := isStronglyCentralFiltration_pLowerCentralSeries p G
    let X := hF.gradedOf i (gradedPieceEquiv p G i x)
    let Y := hF.gradedOf j (gradedPieceEquiv p G j y)
    let Z := hF.gradedOf k (gradedPieceEquiv p G k z)
    ⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆ = 0 := by
  intro hF X Y Z; have h := leibniz_lie X Y Z
  have h1 : ⁅⁅Y, Z⁆, X⁆ = -⁅X, ⁅Y, Z⁆⁆ := by rw [lie_skew]
  have h2 : ⁅⁅Z, X⁆, Y⁆ = ⁅Y, ⁅X, Z⁆⁆ := by
    have hzx : ⁅Z, X⁆ = -⁅X, Z⁆ := by rw [lie_skew]
    rw [hzx, neg_lie, lie_skew (x := Y) (y := ⁅X, Z⁆)]
  rw [h1, h2, h]; abel

/-- **Graded lower $p$-central Lie bracket bridge.** -/
theorem lowerCentral_gradedPiece_lieBracketBridge :
    let hF := isStronglyCentralFiltration_pLowerCentralSeries p G
    (∀ (j k : ℕ) (u : TauCeti.gradedPiece p G j) (v : TauCeti.gradedPiece p G k),
      gradedPieceEquiv p G (j + k + 1) (TauCeti.gradedBracket p G j k u v) =
        hF.gradedBracketBilin j k (gradedPieceEquiv p G j u) (gradedPieceEquiv p G k v)) ∧
    (∀ (j k : ℕ) (u : TauCeti.gradedPiece p G j) (v : TauCeti.gradedPiece p G k),
      ⁅hF.gradedOf j (gradedPieceEquiv p G j u), hF.gradedOf k (gradedPieceEquiv p G k v)⁆ =
        hF.gradedOf (j + k + 1)
          (gradedPieceEquiv p G (j + k + 1) (TauCeti.gradedBracket p G j k u v))) ∧
    (∀ (i j k : ℕ) (x : TauCeti.gradedPiece p G i) (y : TauCeti.gradedPiece p G j)
        (z : TauCeti.gradedPiece p G k),
      let X := hF.gradedOf i (gradedPieceEquiv p G i x)
      let Y := hF.gradedOf j (gradedPieceEquiv p G j y)
      let Z := hF.gradedOf k (gradedPieceEquiv p G k z)
      ⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆ = 0) ∧
    Nonempty ((⨁ k : ℕ, TauCeti.gradedPiece p G k) ≃+ hF.AssociatedGraded) :=
  ⟨fun j k u v ↦ gradedPieceEquiv_gradedBracket p G j k u v, fun j k u v ↦ by
      rw [PaperLib.Subgroup.IsStronglyCentralFiltration.gradedOf_lie_gradedOf,
        gradedPieceEquiv_gradedBracket],
    fun i j k x y z ↦ gradedPieceEquiv_jacobi p G i j k x y z, ⟨associatedGradedAddEquiv p G⟩⟩

/-- Transport of `TauCeti.gradedPow` across `gradedPieceEquiv`. -/
def pLowerCentralGradedPow (k : ℕ) :
    (isStronglyCentralFiltration_pLowerCentralSeries p G).GradedPiece k →
      (isStronglyCentralFiltration_pLowerCentralSeries p G).GradedPiece (k + 1) :=
  fun u ↦ gradedPieceEquiv p G (k + 1) (TauCeti.gradedPow p G k ((gradedPieceEquiv p G k).symm u))

@[simp]
theorem pLowerCentralGradedPow_gradedSymbol (k : ℕ) (x : TauCeti.pLowerCentralSeries p G k) :
    pLowerCentralGradedPow p G k
        ((isStronglyCentralFiltration_pLowerCentralSeries p G).gradedSymbol k x) =
      (isStronglyCentralFiltration_pLowerCentralSeries p G).gradedSymbol (k + 1)
        ⟨(x : G) ^ p, TauCeti.pow_mem_pLowerCentralSeries x.2⟩ := by
  rw [pLowerCentralGradedPow, gradedPieceEquiv_symm_gradedSymbol, TauCeti.gradedPow_gradedMk,
    gradedPieceEquiv_gradedMk]

/-- Complete axiom package for the transported lower $p$-central $p$-power operator. -/
theorem pLowerCentral_gradedPow_axioms :
    let hF := isStronglyCentralFiltration_pLowerCentralSeries p G
    (∀ k, pLowerCentralGradedPow p G k 0 = 0) ∧
    (∀ k (n : ℤ) (u : hF.GradedPiece k),
      pLowerCentralGradedPow p G k (n • u) = n • pLowerCentralGradedPow p G k u) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ u v : hF.GradedPiece k,
      pLowerCentralGradedPow p G k (u + v) =
        pLowerCentralGradedPow p G k u + pLowerCentralGradedPow p G k v) ∧
    (∀ u v : hF.GradedPiece 0,
      pLowerCentralGradedPow p G 0 (u + v) =
        pLowerCentralGradedPow p G 0 u + pLowerCentralGradedPow p G 0 v +
          p.choose 2 • hF.gradedBracketBilin 0 0 v u) ∧
    (∀ {j k : ℕ}, 1 ≤ j → ∀ (u : hF.GradedPiece j) (v : hF.GradedPiece k),
      pLowerCentralGradedPow p G (j + k + 1) (hF.gradedBracketBilin j k u v) =
        hF.gradedPieceCongr (by omega)
          (hF.gradedBracketBilin (j + 1) k (pLowerCentralGradedPow p G j u) v)) ∧
    (∀ {j k : ℕ}, 1 ≤ k → ∀ (u : hF.GradedPiece j) (v : hF.GradedPiece k),
      pLowerCentralGradedPow p G (j + k + 1) (hF.gradedBracketBilin j k u v) =
        hF.gradedPieceCongr (by omega)
          (hF.gradedBracketBilin j (k + 1) u (pLowerCentralGradedPow p G k v))) := by
  intro hF
  have hbr : ∀ (j k : ℕ) (u : hF.GradedPiece j) (v : hF.GradedPiece k),
      (gradedPieceEquiv p G (j + k + 1)).symm (hF.gradedBracketBilin j k u v) =
        TauCeti.gradedBracket p G j k ((gradedPieceEquiv p G j).symm u)
          ((gradedPieceEquiv p G k).symm v) := fun j k u v ↦
    (gradedPieceEquiv p G (j + k + 1)).injective (by
      rw [AddEquiv.apply_symm_apply, gradedPieceEquiv_gradedBracket,
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  refine ⟨fun k ↦ by simp [pLowerCentralGradedPow, TauCeti.gradedPow_zero],
    fun k n u ↦ by simp [pLowerCentralGradedPow, TauCeti.gradedPow_zsmul],
    fun hk u v ↦ by simp [pLowerCentralGradedPow, TauCeti.gradedPow_add_of_one_le hk],
    fun u v ↦ by
      simp only [pLowerCentralGradedPow, map_add, TauCeti.gradedPow_add_zero, map_nsmul]
      rw [gradedPieceEquiv_gradedBracket p G 0 0, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply],
    fun {j k} hj u v ↦ by
      simp only [pLowerCentralGradedPow, hbr j k u v, TauCeti.gradedPow_gradedBracket_left hj,
        gradedPieceEquiv_gradedCast, gradedPieceEquiv_gradedBracket, AddEquiv.apply_symm_apply],
    fun {j k} hk u v ↦ by
      simp only [pLowerCentralGradedPow, hbr j k u v, TauCeti.gradedPow_gradedBracket_right hk,
        gradedPieceEquiv_gradedCast, gradedPieceEquiv_gradedBracket, AddEquiv.apply_symm_apply]⟩

end GradedGeneral

/-- `gradedPieceEquiv` is natural with respect to continuous group homomorphisms. -/
@[simp]
theorem gradedPieceEquiv_gradedMap (p : ℕ) {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (k : ℕ) (u : TauCeti.gradedPiece p G k) :
    gradedPieceEquiv p H k (TauCeti.gradedMap p f hf k u) =
      PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap
        (isStronglyCentralFiltration_pLowerCentralSeries p G)
        (isStronglyCentralFiltration_pLowerCentralSeries p H)
        f (fun m ↦ f.map_pLowerCentralSeries_le hf m) k (gradedPieceEquiv p G k u) := by
  obtain ⟨x, rfl⟩ := TauCeti.gradedMk_surjective (p := p) (G := G) k u
  rw [TauCeti.gradedMap_gradedMk, gradedPieceEquiv_gradedMk, gradedPieceEquiv_gradedMk,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol]

/-- For prime $p$ and profinite `G`, `gradedPiece p G 0` is isomorphic to `G ⧸ proPFrattini`. -/
noncomputable def gradedPieceZeroFrattiniEquiv {p : ℕ} [Fact p.Prime] (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] :
    TauCeti.gradedPiece p G 0 ≃+ Additive (G ⧸ TauCeti.proPFrattini p G) :=
  (TauCeti.gradedPieceZeroEquiv p G).trans
    (QuotientGroup.quotientMulEquivOfEq
      (TauCeti.pLowerCentralSeries_one_eq_proPFrattini Fact.out)).toAdditive

@[simp]
theorem gradedPieceZeroFrattiniEquiv_gradedMkZero {p : ℕ} [Fact p.Prime] (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (g : G) :
    gradedPieceZeroFrattiniEquiv (p := p) G (TauCeti.gradedMkZero p G g) =
      Additive.ofMul (g : G ⧸ TauCeti.proPFrattini p G) := by
  rw [gradedPieceZeroFrattiniEquiv]
  change (QuotientGroup.quotientMulEquivOfEq
      (TauCeti.pLowerCentralSeries_one_eq_proPFrattini Fact.out)).toAdditive
      (TauCeti.gradedPieceZeroEquiv p G (TauCeti.gradedMkZero p G g)) = _
  rw [TauCeti.gradedPieceZeroEquiv_gradedMkZero]; rfl

/-- On a discrete group, `TauCeti.pLowerCentralSeries 0 G k` equals
`(⊤ : Subgroup G).lowerCentralSeries k`. -/
theorem pLowerCentralSeries_zero_eq_lowerCentralSeries (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] (k : ℕ) :
    TauCeti.pLowerCentralSeries 0 G k = (⊤ : Subgroup G).lowerCentralSeries k := by
  rw [TauCeti.pLowerCentralSeries_eq_of_discreteTopology, Subgroup.pLowerCentralSeries_zero_left]

/-- On a discrete group `G`, the associated graded Lie ring of `pLowerCentralSeries 0 G` is
isomorphic as a $\mathbb{Z}$-Lie ring to `Group.LowerCentralLieRing G`. -/
def discretePLowerCentralZeroLieEquiv (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] :
    (isStronglyCentralFiltration_pLowerCentralSeries 0 G).AssociatedGraded ≃ₗ⁅ℤ⁆
      Group.LowerCentralLieRing G :=
  let h0 := isStronglyCentralFiltration_pLowerCentralSeries 0 G
  let hL := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
  have hle : ∀ m, (TauCeti.pLowerCentralSeries 0 G m).map (MonoidHom.id G) ≤
      (⊤ : Subgroup G).lowerCentralSeries m := fun m ↦ by
    rw [Subgroup.map_id, pLowerCentralSeries_zero_eq_lowerCentralSeries]
  have hge : ∀ m, ((⊤ : Subgroup G).lowerCentralSeries m).map (MonoidHom.id G) ≤
      TauCeti.pLowerCentralSeries 0 G m := fun m ↦ by
    rw [Subgroup.map_id, pLowerCentralSeries_zero_eq_lowerCentralSeries]
  let fwd :=
    PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom h0 hL (MonoidHom.id G) hle
  let bwd :=
    PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom hL h0 (MonoidHom.id G) hge
  { toLieHom := fwd, invFun := bwd
    left_inv := fun x ↦ DFunLike.congr_fun
      (by have hc := PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom_comp
            h0 hL h0 (MonoidHom.id G) hge (MonoidHom.id G) hle
          simpa [fwd, bwd, PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom_id]
            using hc.symm : bwd.comp fwd = LieHom.id) x
    right_inv := fun y ↦ DFunLike.congr_fun
      (by have hc := PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom_comp
            hL h0 hL (MonoidHom.id G) hle (MonoidHom.id G) hge
          simpa [fwd, bwd, PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom_id]
            using hc.symm : fwd.comp bwd = LieHom.id) y }

end GradedPieceBridge

/-! ### Section 4: Restricted Lower $p$-Central Series Bridge and Jennings–Lazard $p$-Power Map -/

section RestrictedLowerPCentralBridge

/-- `(⊤ : Subgroup G).pLowerCentralSeries p k ≤ restrictedLowerPCentralSeries p G (k + 1)`. -/
theorem pLowerCentralSeries_le_restrictedLowerPCentralSeries {p : ℕ} (hp : p.Prime)
    (G : Type u) [Group G] (k : ℕ) :
    (⊤ : Subgroup G).pLowerCentralSeries p k ≤
      Subgroup.restrictedLowerPCentralSeries p G (k + 1) := by
  induction k with
  | zero => rw [Subgroup.pLowerCentralSeries_zero, Subgroup.restrictedLowerPCentralSeries_one]
  | succ k ih =>
    rw [Subgroup.pLowerCentralSeries_succ_le_iff]
    exact ⟨fun _ hx ↦ Subgroup.restrictedLowerPCentralSeries_antitone p G
        (by have h2 := hp.two_le; nlinarith)
        (Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp (ih hx)),
      fun _ hx y _ ↦ Subgroup.commutator_restrictedLowerPCentralSeries_le hp G (k + 1) 1
        (Subgroup.commutator_mem_commutator (ih hx)
          ((Subgroup.restrictedLowerPCentralSeries_one p G).symm ▸ Subgroup.mem_top y))⟩

/-- Depth-$1$ exact identity: `pLowerCentralSeries p 1 = restrictedLowerPCentralSeries p G 2`. -/
theorem pLowerCentralSeries_one_eq_restrictedLowerPCentralSeries_two {p : ℕ} (hp : p.Prime)
    (G : Type u) [Group G] :
    (⊤ : Subgroup G).pLowerCentralSeries p 1 = Subgroup.restrictedLowerPCentralSeries p G 2 := by
  refine le_antisymm (pLowerCentralSeries_le_restrictedLowerPCentralSeries hp G 1) ?_
  rw [Subgroup.restrictedLowerPCentralSeries_rec hp G (by omega : 2 ≤ 2),
    Subgroup.top_pLowerCentralSeries_one]
  have hdiv : (2 + p - 1) / p = 1 := by
    have h2 : 2 ≤ p := hp.two_le
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)))
      ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
  rw [hdiv, Subgroup.restrictedLowerPCentralSeries_one, sup_comm]
  exact sup_le_sup (Subgroup.closure_mono fun _ ⟨g, _, h⟩ ↦ ⟨g, h⟩) le_rfl

/-- Canonical graded $\mathbb{Z}$-Lie ring homomorphism from the discrete lower $p$-central
associated graded Lie ring to the restricted lower $p$-central associated graded Lie ring. -/
def pLowerCentralToRestrictedLieHom {p : ℕ} (hp : p.Prime) (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] :
    (isStronglyCentralFiltration_pLowerCentralSeries p G).AssociatedGraded →ₗ⁅ℤ⁆
      (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).AssociatedGraded :=
  PaperLib.Subgroup.IsStronglyCentralFiltration.associatedGradedLieHom
    (isStronglyCentralFiltration_pLowerCentralSeries p G)
    (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G) (MonoidHom.id G)
    fun k ↦ by
      rw [Subgroup.map_id, TauCeti.pLowerCentralSeries_eq_of_discreteTopology]
      exact pLowerCentralSeries_le_restrictedLowerPCentralSeries hp G k

/-- Degree-$0$ additive isomorphism between the two graded pieces ($G / G^p [G, G]$). -/
def pLowerCentralToRestrictedGradedPieceZeroEquiv {p : ℕ} (hp : p.Prime) (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] :
    (isStronglyCentralFiltration_pLowerCentralSeries p G).GradedPiece 0 ≃+
      (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece 0 :=
  let hP := isStronglyCentralFiltration_pLowerCentralSeries p G
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
  have hle : ∀ k, (TauCeti.pLowerCentralSeries p G k).map (MonoidHom.id G) ≤
      Subgroup.restrictedLowerPCentralSeries p G (k + 1) := fun k ↦ by
    rw [Subgroup.map_id, TauCeti.pLowerCentralSeries_eq_of_discreteTopology]
    exact pLowerCentralSeries_le_restrictedLowerPCentralSeries hp G k
  let fwd :=
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap hP hM (MonoidHom.id G) hle 0
  have h1 : Subgroup.restrictedLowerPCentralSeries p G 2 = TauCeti.pLowerCentralSeries p G 1 := by
    rw [TauCeti.pLowerCentralSeries_eq_of_discreteTopology]
    exact (pLowerCentralSeries_one_eq_restrictedLowerPCentralSeries_two hp G).symm
  let bwd : hM.GradedPiece 0 → hP.GradedPiece 0 := fun u ↦
    Quotient.liftOn' (Additive.toMul u)
      (fun x : Subgroup.restrictedLowerPCentralSeries p G 1 ↦
        hP.gradedSymbol 0 ⟨(x : G), TauCeti.mem_pLowerCentralSeries_zero p (x : G)⟩)
      fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hxy
        rw [PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_eq_gradedSymbol_iff]
        exact h1 ▸ hxy
  { toFun := fwd, invFun := bwd, map_add' := fwd.map_add
    left_inv := fun u ↦ by
      obtain ⟨x, rfl⟩ := hP.gradedSymbol_surjective 0 u
      rw [PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol]
      change bwd (hM.gradedSymbol 0 _) = _
      rw [PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_def]; rfl
    right_inv := fun u ↦ by
      obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective 0 u
      have hb : bwd (hM.gradedSymbol 0 x) =
          hP.gradedSymbol 0 ⟨(x : G), TauCeti.mem_pLowerCentralSeries_zero p (x : G)⟩ := by
        rw [PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_def]; rfl
      rw [hb, PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol]; rfl }

/-- Every graded piece of Zassenhaus's restricted lower $p$-central series is killed by $p$. -/
theorem restrictedGradedPiece_nsmul_prime_eq_zero {p : ℕ} (hp : p.Prime) (G : Type u) [Group G]
    (n : ℕ)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    p • u = 0 := by
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
  obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective n u
  rw [← hM.gradedSymbol_pow, hM.gradedSymbol_eq_zero_iff]
  exact Subgroup.restrictedLowerPCentralSeries_antitone p G
    (by have h2 := hp.two_le; nlinarith)
    (Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp x.2)

/-- Explicit $\mathbb{F}_p$-module structure on the $n$-th restricted graded piece. -/
@[instance_reducible]
def restrictedGradedPieceModuleZMod {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] (n : ℕ) :
    Module (ZMod p)
      ((Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :=
  AddCommGroup.zmodModule (restrictedGradedPiece_nsmul_prime_eq_zero hp G n)

/-- Scoped $\mathbb{F}_p$-module instance on the $n$-th restricted graded piece. -/
scoped instance instModuleZModRestrictedGradedPiece {p : ℕ} [Fact p.Prime] (G : Type u) [Group G]
    (n : ℕ) :
    Module (ZMod p)
      ((Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
        (Fact.out : p.Prime) G).GradedPiece n) :=
  restrictedGradedPieceModuleZMod (Fact.out : p.Prime) G n

/-- The graded Lie bracket on Zassenhaus's restricted lower $p$-central series is
$\mathbb{F}_p$-bilinear. -/
def restrictedGradedBracketBilinZMod {p : ℕ} [Fact p.Prime] (G : Type u) [Group G] (m n : ℕ) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
      (Fact.out : p.Prime) G
    hM.GradedPiece m →ₗ[ZMod p] hM.GradedPiece n →ₗ[ZMod p] hM.GradedPiece (m + n + 1) :=
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
    (Fact.out : p.Prime) G
  { toFun := fun u ↦
      { toFun := fun v ↦ hM.gradedBracketBilin m n u v
        map_add' := fun v₁ v₂ ↦ map_add (hM.gradedBracketBilin m n u) v₁ v₂
        map_smul' := fun c v ↦ by
          rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod p), RingHom.id_apply,
            Nat.cast_smul_eq_nsmul (ZMod p)]
          exact map_nsmul (hM.gradedBracketBilin m n u) c.val v }
    map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦
      DFunLike.congr_fun (map_add (hM.gradedBracketBilin m n) u₁ u₂) v
    map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
      change hM.gradedBracketBilin m n (c • u) v = c • hM.gradedBracketBilin m n u v
      rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod p),
        Nat.cast_smul_eq_nsmul (ZMod p)]
      exact DFunLike.congr_fun (map_nsmul (hM.gradedBracketBilin m n) c.val u) v }

/-- **Weight bound for two-generator lower central subgroups in the Zassenhaus filtration.** -/
theorem lowerCentralSeries_closure_pair_le_restrictedLowerPCentralSeries {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] {a b : ℕ} {x z : G}
    (hx : x ∈ Subgroup.restrictedLowerPCentralSeries p G a)
    (hz : z ∈ Subgroup.restrictedLowerPCentralSeries p G b) (hab : a ≤ b) :
    ∀ {m : ℕ}, 1 ≤ m →
      (Subgroup.closure ({x, z} : Set G)).lowerCentralSeries m ≤
        Subgroup.restrictedLowerPCentralSeries p G (m * a + b) := by
  intro m hm; induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, one_mul, Subgroup.lowerCentralSeries_succ,
        Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_closure_pair_le_of_normal
        (Subgroup.commutator_restrictedLowerPCentralSeries_le hp G a b
          (Subgroup.commutator_mem_commutator hx hz))
    | succ k' =>
      rw [Subgroup.lowerCentralSeries_succ]
      have hH : Subgroup.closure ({x, z} : Set G) ≤
          Subgroup.restrictedLowerPCentralSeries p G a := by
        rw [Subgroup.closure_le]; rintro g (rfl | rfl)
        · exact hx
        · exact Subgroup.restrictedLowerPCentralSeries_antitone p G hab hz
      have hc := Subgroup.commutator_restrictedLowerPCentralSeries_le hp G ((k' + 1) * a + b) a
      rw [(by ring : (k' + 1) * a + b + a = (k' + 1 + 1) * a + b)] at hc
      exact (Subgroup.commutator_mono (ih (by omega)) hH).trans hc

private theorem pow_prime_congr_restrictedLowerPCentralSeries {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] (n : ℕ) {x y : G}
    (hx : x ∈ Subgroup.restrictedLowerPCentralSeries p G (n + 1))
    (hxy : x⁻¹ * y ∈ Subgroup.restrictedLowerPCentralSeries p G (n + 2)) :
    (x ^ p)⁻¹ * y ^ p ∈ Subgroup.restrictedLowerPCentralSeries p G (p * (n + 1) + 1) := by
  set z : G := x⁻¹ * y; have hy : y = x * z := by simp [z]
  rw [hy]; obtain ⟨c, hc, hhp⟩ := Group.exists_hallPetrescu x z p
  set P : G := ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod
  have hrel : (x ^ p)⁻¹ * (x * z) ^ p = z ^ p * P⁻¹ := by
    have h1 : x ^ p * (z ^ p * P⁻¹) = (x * z) ^ p := by rw [← mul_assoc, hhp, mul_inv_cancel_right]
    rw [← h1, inv_mul_cancel_left]
  rw [hrel]; refine Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)
  · exact Subgroup.restrictedLowerPCentralSeries_antitone p G
      (by have h2 := hp.two_le; nlinarith)
      (Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp hxy)
  · refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
    rcases List.mem_map.mp hg with ⟨k, hk, rfl⟩
    rcases List.mem_range'.mp hk with ⟨i, hi, rfl⟩
    have h2 : 2 ≤ p := hp.two_le; have hkp : 2 + 1 * i ≤ p := by omega
    have hck := lowerCentralSeries_closure_pair_le_restrictedLowerPCentralSeries hp hx hxy
      (by omega) (by omega : 1 ≤ (2 + 1 * i) - 1) (hc (2 + 1 * i) (by omega) hkp)
    have hidx : (2 + 1 * i - 1) * (n + 1) + (n + 2) = (2 + 1 * i) * (n + 1) + 1 := by
      have hs : 2 + 1 * i - 1 = 1 + i := by omega
      rw [hs]; ring
    rw [hidx] at hck
    by_cases hkeq : 2 + 1 * i = p
    · rw [hkeq, Nat.choose_self, pow_one]; rwa [hkeq] at hck
    · rcases hp.dvd_choose_self (by omega) (lt_of_le_of_ne hkp hkeq) with ⟨q, hq⟩
      rw [hq, pow_mul]; refine Subgroup.pow_mem _ ?_ q
      have h1 : n + 1 ≤ (2 + 1 * i) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      exact Subgroup.restrictedLowerPCentralSeries_antitone p G (by nlinarith)
        (Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp hck)

/-- **Jennings–Lazard $p$-power operation** $u \mapsto u^{[p]}$ on the graded pieces of
Zassenhaus's restricted lower $p$-central series, mapping degree $n$ to degree $p(n + 1) - 1$. -/
def restrictedGradedPow {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] (n : ℕ) :
    (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n →
      (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece
        (p * (n + 1) - 1) :=
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
  fun u ↦ Quotient.liftOn' (Additive.toMul u)
    (fun x : Subgroup.restrictedLowerPCentralSeries p G (n + 1) ↦
      hM.gradedSymbol (p * (n + 1) - 1)
        ⟨(x : G) ^ p, (Nat.sub_add_cancel (Nat.mul_pos hp.pos (Nat.succ_pos n))) ▸
          Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp x.2⟩)
    fun x y hxy ↦ by
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hxy
      rw [PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_eq_gradedSymbol_iff]
      have hs : p * (n + 1) - 1 + 1 + 1 = p * (n + 1) + 1 :=
        congrArg (· + 1) (Nat.sub_add_cancel (Nat.mul_pos hp.pos (Nat.succ_pos n)))
      rw [hs]; exact pow_prime_congr_restrictedLowerPCentralSeries hp n x.2 hxy

@[simp]
theorem restrictedGradedPow_gradedSymbol {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] (n : ℕ)
    (x : Subgroup.restrictedLowerPCentralSeries p G (n + 1)) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
    restrictedGradedPow hp G n (hM.gradedSymbol n x) =
      hM.gradedSymbol (p * (n + 1) - 1)
        ⟨(x : G) ^ p, (Nat.sub_add_cancel (Nat.mul_pos hp.pos (Nat.succ_pos n))) ▸
          Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp x.2⟩ := by
  intro hM; rw [restrictedGradedPow,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_def]; rfl

@[simp]
theorem restrictedGradedPow_zero {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] (n : ℕ) :
    restrictedGradedPow hp G n 0 = 0 := by
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
  rw [← hM.gradedSymbol_one n, restrictedGradedPow_gradedSymbol]; simp [hM.gradedSymbol_eq_zero_iff]

/-- Natural-number scalar homogeneity of `restrictedGradedPow`. -/
theorem restrictedGradedPow_nsmul {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] (n k : ℕ)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    restrictedGradedPow hp G n (k • u) = k • restrictedGradedPow hp G n u := by
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
  obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective n u
  rw [← hM.gradedSymbol_pow, restrictedGradedPow_gradedSymbol, restrictedGradedPow_gradedSymbol,
    ← hM.gradedSymbol_pow]
  congr 1; ext; change ((x : G) ^ k) ^ p = ((x : G) ^ p) ^ k; rw [← pow_mul, ← pow_mul, mul_comm]

/-- Integer scalar homogeneity of `restrictedGradedPow`. -/
theorem restrictedGradedPow_zsmul {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] (n : ℕ) (k : ℤ)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    restrictedGradedPow hp G n (k • u) = k • restrictedGradedPow hp G n u := by
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
  obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective n u
  rw [← hM.gradedSymbol_zpow, restrictedGradedPow_gradedSymbol, restrictedGradedPow_gradedSymbol,
    ← hM.gradedSymbol_zpow]
  congr 1; ext; change ((x : G) ^ k) ^ p = ((x : G) ^ p) ^ k
  rw [← zpow_natCast ((x : G) ^ k), ← zpow_natCast (x : G), ← zpow_mul, ← zpow_mul, mul_comm]

@[simp]
theorem restrictedGradedPow_neg {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] (n : ℕ)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    restrictedGradedPow hp G n (-u) = -restrictedGradedPow hp G n u := by
  simpa using restrictedGradedPow_zsmul hp G n (-1) u

/-- Frobenius scalar homogeneity $(c \cdot u)^{[p]} = c^p \cdot u^{[p]}$ over $\mathbb{F}_p$. -/
theorem restrictedGradedPow_zmod_smul {p : ℕ} [Fact p.Prime] (G : Type u) [Group G] (n : ℕ)
    (c : ZMod p)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
      (Fact.out : p.Prime) G).GradedPiece n) :
    restrictedGradedPow (Fact.out : p.Prime) G n (c • u) =
      (c ^ p) • restrictedGradedPow (Fact.out : p.Prime) G n u := by
  rw [ZMod.pow_card, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod p),
    Nat.cast_smul_eq_nsmul (ZMod p)]
  exact restrictedGradedPow_nsmul (Fact.out : p.Prime) G n c.val u

/-- Naturality of `restrictedGradedPow` with respect to group homomorphisms. -/
theorem restrictedGradedPow_map {p : ℕ} (hp : p.Prime) {G : Type u} {H : Type v}
    [Group G] [Group H] (φ : G →* H) (n : ℕ)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    let hMG := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
    let hMH := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp H
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap hMG hMH φ
        (fun k ↦ Subgroup.map_restrictedLowerPCentralSeries_le p φ (k + 1)) (p * (n + 1) - 1)
        (restrictedGradedPow hp G n u) =
      restrictedGradedPow hp H n
        (PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap hMG hMH φ
          (fun k ↦ Subgroup.map_restrictedLowerPCentralSeries_le p φ (k + 1)) n u) := by
  intro hMG hMH; obtain ⟨x, rfl⟩ := hMG.gradedSymbol_surjective n u
  rw [restrictedGradedPow_gradedSymbol,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol,
    restrictedGradedPow_gradedSymbol]
  congr 1; ext; exact map_pow φ (x : G) p

/-- Every element commutes with its $p$-th power in the graded Lie algebra: $[u^{[p]}, u] = 0$. -/
theorem gradedBracketBilin_restrictedGradedPow_self {p : ℕ} (hp : p.Prime) (G : Type u) [Group G]
    (n : ℕ)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
    hM.gradedBracketBilin (p * (n + 1) - 1) n (restrictedGradedPow hp G n u) u = 0 := by
  intro hM; obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective n u
  rw [restrictedGradedPow_gradedSymbol, hM.gradedBracketBilin_gradedSymbol,
    hM.gradedSymbol_eq_zero_iff]
  change ⁅(x : G) ^ p, (x : G)⁆ ∈ _
  rw [commutatorElement_eq_one_iff_commute.mpr (Commute.pow_left rfl p)]
  exact Subgroup.one_mem _

/-- Additivity of `restrictedGradedPow` on symbols of commuting elements. -/
theorem restrictedGradedPow_add_of_commute {p : ℕ} (hp : p.Prime) {G : Type u} [Group G] (n : ℕ)
    (x y : Subgroup.restrictedLowerPCentralSeries p G (n + 1))
    (hxy : Commute (x : G) (y : G)) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
    restrictedGradedPow hp G n (hM.gradedSymbol n x + hM.gradedSymbol n y) =
      restrictedGradedPow hp G n (hM.gradedSymbol n x) +
        restrictedGradedPow hp G n (hM.gradedSymbol n y) := by
  intro hM
  rw [← hM.gradedSymbol_mul, restrictedGradedPow_gradedSymbol, restrictedGradedPow_gradedSymbol,
    restrictedGradedPow_gradedSymbol, ← hM.gradedSymbol_mul]
  congr 1; ext; exact hxy.mul_pow p

/-- On a commutative group, `restrictedGradedPow` is globally additive in every degree. -/
theorem restrictedGradedPow_add_of_isMulCommutative {p : ℕ} (hp : p.Prime) (G : Type u) [Group G]
    [IsMulCommutative G] (n : ℕ)
    (u v : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n)
      :
    restrictedGradedPow hp G n (u + v) =
      restrictedGradedPow hp G n u + restrictedGradedPow hp G n v := by
  let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
  obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective n u
  obtain ⟨y, rfl⟩ := hM.gradedSymbol_surjective n v
  exact restrictedGradedPow_add_of_commute hp n x y (IsMulCommutative.is_comm.comm (x : G) (y : G))

/-- **Characteristic-$2$ Jacobson additivity formula**:
$(u + v)^{[2]} = u^{[2]} + v^{[2]} + [u, v]$. -/
theorem restrictedGradedPow_add_two (G : Type u) [Group G] (n : ℕ)
    (u v : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
      Nat.prime_two G).GradedPiece n) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries Nat.prime_two G
    restrictedGradedPow Nat.prime_two G n (u + v) =
      restrictedGradedPow Nat.prime_two G n u + restrictedGradedPow Nat.prime_two G n v +
        hM.gradedPieceCongr (by omega : n + n + 1 = 2 * (n + 1) - 1)
          (hM.gradedBracketBilin n n u v) := by
  intro hM; obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective n u
  obtain ⟨y, rfl⟩ := hM.gradedSymbol_surjective n v
  rw [← hM.gradedSymbol_mul, restrictedGradedPow_gradedSymbol, restrictedGradedPow_gradedSymbol,
    restrictedGradedPow_gradedSymbol, hM.gradedBracketBilin_gradedSymbol,
    hM.gradedPieceCongr_gradedSymbol]
  have hid : ((x : G) * (y : G)) ^ 2 = (x : G) ^ 2 * ⁅(x : G)⁻¹, (y : G)⁆ * (y : G) ^ 2 := by
    simp only [sq, commutatorElement_def, inv_inv]; group
  have h2deg : 2 * (n + 1) - 1 + 1 = 2 * (n + 1) := by omega
  have hbr : ⁅(x : G)⁻¹, (y : G)⁆ ∈
      Subgroup.restrictedLowerPCentralSeries 2 G (2 * (n + 1) - 1 + 1) :=
    (by omega : n + n + 1 = 2 * (n + 1) - 1) ▸
      hM.commutatorElement_mem_add_one (Subgroup.inv_mem _ x.2) y.2
  have hprod :
      hM.gradedSymbol (2 * (n + 1) - 1) ⟨((x * y : _) : G) ^ 2,
        h2deg ▸ Subgroup.pow_two_mem_restrictedLowerPCentralSeries (x * y).2⟩ =
      hM.gradedSymbol (2 * (n + 1) - 1)
          ⟨(x : G) ^ 2, h2deg ▸ Subgroup.pow_two_mem_restrictedLowerPCentralSeries x.2⟩ +
        hM.gradedSymbol (2 * (n + 1) - 1) ⟨⁅(x : G)⁻¹, (y : G)⁆, hbr⟩ +
        hM.gradedSymbol (2 * (n + 1) - 1)
          ⟨(y : G) ^ 2, h2deg ▸ Subgroup.pow_two_mem_restrictedLowerPCentralSeries y.2⟩ := by
    rw [← hM.gradedSymbol_mul, ← hM.gradedSymbol_mul]; congr 1; ext; exact hid
  rw [hprod]
  have hsign :
      hM.gradedSymbol (2 * (n + 1) - 1) ⟨⁅(x : G)⁻¹, (y : G)⁆, hbr⟩ =
        hM.gradedSymbol (2 * (n + 1) - 1) ⟨⁅(x : G), (y : G)⁆,
          (by omega : n + n + 1 = 2 * (n + 1) - 1) ▸ hM.commutatorElement_mem_add_one x.2 y.2⟩ := by
    have h1 :
        hM.gradedSymbol (2 * (n + 1) - 1) ⟨⁅(x : G)⁻¹, (y : G)⁆, hbr⟩ =
          hM.gradedPieceCongr (by omega : n + n + 1 = 2 * (n + 1) - 1)
            (hM.gradedBracketBilin n n (-hM.gradedSymbol n x) (hM.gradedSymbol n y)) := by
      rw [← hM.gradedSymbol_inv, hM.gradedBracketBilin_gradedSymbol,
        hM.gradedPieceCongr_gradedSymbol]; rfl
    have h2 : ∀ w : hM.GradedPiece (2 * (n + 1) - 1), -w = w := fun w ↦
      neg_eq_of_add_eq_zero_right (two_nsmul w ▸
        restrictedGradedPiece_nsmul_prime_eq_zero Nat.prime_two G (2 * (n + 1) - 1) w)
    rw [h1, map_neg, LinearMap.neg_apply, map_neg, h2, hM.gradedBracketBilin_gradedSymbol,
      hM.gradedPieceCongr_gradedSymbol]
  rw [hsign]; abel

/-- Iterated left-nested bracket $\mathrm{ad}_x^k(y) = [x, [x, \dots, [x, y]\dots]]$. -/
def iteratedLieBracket {L : Type*} [Bracket L L] (x : L) : ℕ → L → L
  | 0, y => y
  | k + 1, y => ⁅x, iteratedLieBracket x k y⁆

@[simp]
theorem iteratedLieBracket_zero {L : Type*} [Bracket L L] (x y : L) :
    iteratedLieBracket x 0 y = y := by rw [iteratedLieBracket]

@[simp]
theorem iteratedLieBracket_succ {L : Type*} [Bracket L L] (x y : L) (k : ℕ) :
    iteratedLieBracket x (k + 1) y = ⁅x, iteratedLieBracket x k y⁆ := by rw [iteratedLieBracket]

/-- **Characteristic-$2$ Jacobson adjoint identity**: $[u^{[2]}, v] = [u, [u, v]]$. -/
theorem gradedBracketBilin_restrictedGradedPow_two (G : Type u) [Group G] (m n : ℕ)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
      Nat.prime_two G).GradedPiece m)
    (v : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
      Nat.prime_two G).GradedPiece n) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries Nat.prime_two G
    hM.gradedBracketBilin (2 * (m + 1) - 1) n (restrictedGradedPow Nat.prime_two G m u) v =
      hM.gradedPieceCongr (by omega : m + (m + n + 1) + 1 = 2 * (m + 1) - 1 + n + 1)
        (hM.gradedBracketBilin m (m + n + 1) u (hM.gradedBracketBilin m n u v)) := by
  intro hM; obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective m u
  obtain ⟨y, rfl⟩ := hM.gradedSymbol_surjective n v
  rw [restrictedGradedPow_gradedSymbol, hM.gradedBracketBilin_gradedSymbol,
    hM.gradedBracketBilin_gradedSymbol, hM.gradedBracketBilin_gradedSymbol,
    hM.gradedPieceCongr_gradedSymbol,
      PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_eq_gradedSymbol_iff]
  have hinv : ⁅(x : G) ^ 2, (y : G)⁆⁻¹ * ⁅(x : G), ⁅(x : G), (y : G)⁆⁆ =
      (⁅(x : G), (y : G)⁆ ^ 2)⁻¹ := by
    have hid : ⁅(x : G) ^ 2, (y : G)⁆ =
        ⁅(x : G), ⁅(x : G), (y : G)⁆⁆ * ⁅(x : G), (y : G)⁆ ^ 2 := by
      simp only [commutatorElement_def, sq]; group
    rw [hid, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [hinv]; refine Subgroup.inv_mem _ ?_
  have hc : ⁅(x : G), (y : G)⁆ ∈ Subgroup.restrictedLowerPCentralSeries 2 G (m + n + 2) :=
    (by ring : m + 1 + (n + 1) = m + n + 2) ▸
      Subgroup.commutator_restrictedLowerPCentralSeries_le Nat.prime_two G (m + 1) (n + 1)
        (Subgroup.commutator_mem_commutator x.2 y.2)
  exact Subgroup.restrictedLowerPCentralSeries_antitone 2 G (by omega)
    (Subgroup.pow_two_mem_restrictedLowerPCentralSeries hc)

private theorem sum_one_add_pow_eq_sum_choose {R : Type*} [Ring R] (D : R) :
    ∀ r : ℕ, ∑ j ∈ Finset.range r, (1 + D) ^ j =
      ∑ k ∈ Finset.range r, (r.choose (k + 1) : R) * D ^ k
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, sum_one_add_pow_eq_sum_choose D r,
      Finset.sum_range_succ (f := fun k ↦ ((r + 1).choose (k + 1) : R) * D ^ k)]
    have hpow : (1 + D) ^ r = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * D ^ k := by
      calc (1 + D) ^ r = (D + 1) ^ r := by rw [add_comm]
        _ = ∑ k ∈ Finset.range (r + 1), D ^ k * (1 : R) ^ (r - k) * (r.choose k : R) :=
              (Commute.one_right D).add_pow r
        _ = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * D ^ k :=
              Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, Nat.cast_comm]
    rw [hpow, Finset.sum_range_succ (f := fun k ↦ (r.choose k : R) * D ^ k), ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← add_mul, Nat.choose_succ_succ, Nat.cast_add, add_comm]
    · simp [Nat.choose_self]

private def groupAdIter {G : Type u} [Group G] (x : G) : ℕ → G → G
  | 0, y => y
  | k + 1, y => ⁅x, groupAdIter x k y⁆

private theorem groupAdIter_mem_restrictedLowerPCentralSeries {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] {m n : ℕ} {x y : G}
    (hx : x ∈ Subgroup.restrictedLowerPCentralSeries p G (m + 1))
    (hy : y ∈ Subgroup.restrictedLowerPCentralSeries p G (n + 1)) :
    ∀ k : ℕ, groupAdIter x k y ∈
      Subgroup.restrictedLowerPCentralSeries p G (k * (m + 1) + (n + 1))
  | 0 => by simpa [groupAdIter] using hy
  | k + 1 => by
    have ih := groupAdIter_mem_restrictedLowerPCentralSeries hp hx hy k
    simpa [groupAdIter, (by ring : m + 1 + (k * (m + 1) + (n + 1)) = (k + 1) * (m + 1) + (n + 1))]
      using Subgroup.commutator_restrictedLowerPCentralSeries_le hp G
        (m + 1) (k * (m + 1) + (n + 1)) (Subgroup.commutator_mem_commutator hx ih)

private theorem gradedOf_groupAdIter {p : ℕ} (hp : p.Prime) {G : Type u} [Group G] {m n : ℕ}
    (x : Subgroup.restrictedLowerPCentralSeries p G (m + 1))
    (y : Subgroup.restrictedLowerPCentralSeries p G (n + 1)) :
    ∀ k : ℕ,
      let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
      hM.gradedOf (k * (m + 1) + n)
        (hM.gradedSymbol (k * (m + 1) + n)
          ⟨groupAdIter (x : G) k (y : G),
            (by ring : k * (m + 1) + n + 1 = k * (m + 1) + (n + 1)) ▸
              groupAdIter_mem_restrictedLowerPCentralSeries hp x.2 y.2 k⟩) =
        iteratedLieBracket (hM.gradedOf m (hM.gradedSymbol m x)) k
          (hM.gradedOf n (hM.gradedSymbol n y))
  | 0 => by
    intro hM
    rw [iteratedLieBracket_zero, ← hM.gradedOf_gradedPieceCongr (by ring : 0 * (m + 1) + n = n),
      hM.gradedPieceCongr_gradedSymbol]; rfl
  | k + 1 => by
    intro hM
    rw [iteratedLieBracket_succ, ← gradedOf_groupAdIter hp x y k,
      PaperLib.Subgroup.IsStronglyCentralFiltration.gradedOf_gradedSymbol_lie,
      ← hM.gradedOf_gradedPieceCongr (by ring : m + (k * (m + 1) + n) + 1 = (k + 1) * (m + 1) + n),
      hM.gradedPieceCongr_gradedSymbol]; rfl

private theorem commutator_pow_eq_groupAdIter_mod {p : ℕ} (hp : p.Prime) {G : Type u} [Group G]
    {M K : Subgroup G} [hM : M.Normal] [K.Normal] (hcomm : ⁅M, M⁆ ≤ K) {x y : G}
    (hxy : ⁅x, y⁆ ∈ M) (hpow : ∀ k < p - 1, groupAdIter x (k + 1) y ^ p ∈ K) :
    (⁅x ^ p, y⁆)⁻¹ * groupAdIter x p y ∈ K := by
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  let N : Subgroup (G ⧸ K) := M.map π
  let _instCommN : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun ⟨_, a₀, ha₀, rfl⟩ ⟨_, b₀, hb₀, rfl⟩ ↦ by
        ext; change (a₀ : G ⧸ K) * (b₀ : G ⧸ K) = (b₀ : G ⧸ K) * (a₀ : G ⧸ K)
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have hmem : (a₀ * b₀)⁻¹ * (b₀ * a₀) = ⁅b₀⁻¹, a₀⁻¹⁆ := by
          rw [commutatorElement_def, inv_inv, inv_inv, mul_inv_rev]; group
        rw [hmem]
        exact hcomm (Subgroup.commutator_mem_commutator (M.inv_mem hb₀) (M.inv_mem ha₀)) }
  let conjN : N →* N :=
    { toFun := fun a ↦ ⟨π x * (a : G ⧸ K) * (π x)⁻¹, by
        rcases a.2 with ⟨a₀, ha₀, h⟩; exact ⟨x * a₀ * x⁻¹, hM.conj_mem a₀ ha₀ x, by simp [← h]⟩⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp [mul_assoc] }
  let C : Module.End ℤ (Additive N) := AddMonoidHom.toIntLinearMap
    { toFun := fun a ↦ Additive.ofMul (conjN (Additive.toMul a))
      map_zero' := congrArg Additive.ofMul conjN.map_one
      map_add' := fun _ _ ↦ congrArg Additive.ofMul (conjN.map_mul _ _) }
  let D : Module.End ℤ (Additive N) := C - LinearMap.id
  have hCD : C = 1 + D := by ext a; simp [D]
  have hD_apply : ∀ (w : G) (hw : w ∈ M), D (Additive.ofMul ⟨π w, ⟨w, hw, rfl⟩⟩) =
      Additive.ofMul ⟨π ⁅x, w⁆, ⟨⁅x, w⁆, by
        rw [commutatorElement_def]; exact M.mul_mem (hM.conj_mem w hw x) (M.inv_mem hw),
        rfl⟩⟩ := fun w hw ↦ by
    change Additive.ofMul (conjN ⟨π w, ⟨w, hw, rfl⟩⟩) - Additive.ofMul ⟨π w, ⟨w, hw, rfl⟩⟩ = _
    rw [sub_eq_add_neg]; change Additive.ofMul (conjN ⟨π w, ⟨w, hw, rfl⟩⟩ * ⟨π w, ⟨w, hw, rfl⟩⟩⁻¹) =
      _
    apply congrArg Additive.ofMul; ext; simp [conjN, commutatorElement_def, mul_assoc]
  let c0 : Additive N := Additive.ofMul ⟨π ⁅x, y⁆, ⟨⁅x, y⁆, hxy, rfl⟩⟩
  have hpow_comm : ∀ r : ℕ, ∃ hmem : ⁅x ^ r, y⁆ ∈ M,
      Additive.ofMul ⟨π ⁅x ^ r, y⁆, ⟨⁅x ^ r, y⁆, hmem, rfl⟩⟩ =
        (∑ j ∈ Finset.range r, C ^ j) c0 := by
    intro r; induction r with
    | zero => refine ⟨by simp, ?_⟩
              simp only [pow_zero, commutatorElement_one_left, Finset.range_zero, Finset.sum_empty,
                LinearMap.zero_apply]; change Additive.ofMul (1 : N) = 0; rfl
    | succ r ih =>
      rcases ih with ⟨hmem, heq⟩
      have hstep : ⁅x ^ (r + 1), y⁆ = (x * ⁅x ^ r, y⁆ * x⁻¹) * ⁅x, y⁆ := by
        rw [pow_succ', commutatorElement_def, commutatorElement_def, commutatorElement_def]; group
      have hmem' : ⁅x ^ (r + 1), y⁆ ∈ M := by rw [hstep]; exact M.mul_mem (hM.conj_mem _ hmem x) hxy
      refine ⟨hmem', ?_⟩
      have hmul : Additive.ofMul ⟨π ⁅x ^ (r + 1), y⁆, ⟨_, hmem', rfl⟩⟩ =
          C (Additive.ofMul ⟨π ⁅x ^ r, y⁆, ⟨_, hmem, rfl⟩⟩) + c0 := by
        change Additive.ofMul ⟨π ⁅x ^ (r + 1), y⁆, ⟨_, hmem', rfl⟩⟩ =
          Additive.ofMul (conjN ⟨π ⁅x ^ r, y⁆, ⟨_, hmem, rfl⟩⟩ * ⟨π ⁅x, y⁆, ⟨_, hxy, rfl⟩⟩)
        congr 1; ext; simp [hstep, conjN, mul_assoc]
      rw [hmul, heq, Finset.sum_range_succ', LinearMap.add_apply, pow_zero, one_apply_eq_self,
        LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', mul_apply_eq_comp]
  have hD_iter : ∀ k : ℕ, ∃ hmem : groupAdIter x (k + 1) y ∈ M,
      (D ^ k) c0 = Additive.ofMul ⟨π (groupAdIter x (k + 1) y), ⟨_, hmem, rfl⟩⟩ := by
    intro k; induction k with
    | zero => exact ⟨hxy, by simp [c0, groupAdIter]⟩
    | succ k ih =>
      rcases ih with ⟨hmem, heq⟩
      have hmem' : groupAdIter x (k + 2) y ∈ M := by
        change ⁅x, groupAdIter x (k + 1) y⁆ ∈ M
        rw [commutatorElement_def]; exact M.mul_mem (hM.conj_mem _ hmem x) (M.inv_mem hmem)
      exact ⟨hmem', by rw [pow_succ', mul_apply_eq_comp, heq, hD_apply _ hmem]; rfl⟩
  rcases hpow_comm p with ⟨_, hxp_eq⟩
  rw [hCD, sum_one_add_pow_eq_sum_choose D p, LinearMap.sum_apply] at hxp_eq
  have h2 : 2 ≤ p := hp.two_le
  have hvanish : ∀ k ∈ Finset.range (p - 1),
      (((p.choose (k + 1) : Module.End ℤ (Additive N)) * D ^ k) c0) = 0 := by
    intro k hk; rw [Finset.mem_range] at hk
    rcases hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega) with ⟨q, hq⟩
    rcases hD_iter k with ⟨hmemk, hDk⟩
    have hkill : p • (D ^ k) c0 = 0 := by
      rw [hDk]; change Additive.ofMul (⟨π (groupAdIter x (k + 1) y), ⟨_, hmemk, rfl⟩⟩ ^ p) =
        Additive.ofMul (1 : N)
      congr 1; ext; change (π (groupAdIter x (k + 1) y)) ^ p = 1; rw [← map_pow]
      exact MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' K).symm ▸ hpow k hk)
    have hsmul : ((p.choose (k + 1) : Module.End ℤ (Additive N)) * D ^ k) c0 =
        (p.choose (k + 1)) • (D ^ k) c0 := by
      rw [mul_apply_eq_comp]
      exact Nat.cast_smul_eq_nsmul (Module.End ℤ (Additive N)) (p.choose (k + 1)) ((D ^ k) c0)
    rw [hsmul, hq, mul_nsmul, hkill, smul_zero]
  have hp_pos : p = (p - 1) + 1 := by omega
  have hsplit : ∑ d ∈ Finset.range p, (((p.choose (d +
    1) : Module.End ℤ (Additive N)) * D ^ d) c0) =
      (∑ d ∈ Finset.range (p - 1), (((p.choose (d + 1) : Module.End ℤ (Additive N)) * D ^ d) c0)) +
      (((p.choose p : Module.End ℤ (Additive N)) * D ^ (p - 1)) c0) := by
    conv_lhs => rw [hp_pos]
    rw [Finset.sum_range_succ, ← hp_pos]
  rw [hsplit, Finset.sum_eq_zero hvanish, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    at hxp_eq
  rcases hD_iter (p - 1) with ⟨_, hDp⟩; rw [hDp] at hxp_eq
  have hpi : π ⁅x ^ p, y⁆ = π (groupAdIter x p y) := by
    simpa [← hp_pos] using congrArg (fun a : Additive N ↦ ((Additive.toMul a : N) : G ⧸ K)) hxp_eq
  rcases (QuotientGroup.mk'_eq_mk' K).mp hpi with ⟨z, hzK, hz⟩
  exact (by rw [← hz, inv_mul_cancel_left] : ⁅x ^ p, y⁆⁻¹ * groupAdIter x p y = z) ▸ hzK

/-- **General-prime Jacobson adjoint identity under commutator abelianization**:
$[u^{[p]}, v] = \mathrm{ad}_u^p(v)$ whenever
$[M_{m+n+2}(G), M_{m+n+2}(G)] \le M_{p(m+1)+n+2}(G)$. -/
theorem gradedBracketBilin_restrictedGradedPow_of_abelian_commutator {p : ℕ} (hp : p.Prime)
    (G : Type u) [Group G] (m n : ℕ)
    (hcomm : ⁅Subgroup.restrictedLowerPCentralSeries p G (m + n + 2),
        Subgroup.restrictedLowerPCentralSeries p G (m + n + 2)⁆ ≤
      Subgroup.restrictedLowerPCentralSeries p G (p * (m + 1) + (n + 1) + 1))
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece m)
    (v : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
    ⁅hM.gradedOf (p * (m + 1) - 1) (restrictedGradedPow hp G m u), hM.gradedOf n v⁆ =
      iteratedLieBracket (hM.gradedOf m u) p (hM.gradedOf n v) := by
  intro hM; obtain ⟨x, rfl⟩ := hM.gradedSymbol_surjective m u
  obtain ⟨y, rfl⟩ := hM.gradedSymbol_surjective n v
  rw [restrictedGradedPow_gradedSymbol,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedOf_gradedSymbol_lie,
      ← gradedOf_groupAdIter hp x y p]
  have hdeg : p * (m + 1) - 1 + n + 1 = p * (m + 1) + n := by
    have h1 : 1 ≤ p * (m + 1) := Nat.mul_pos hp.pos (Nat.succ_pos m); omega
  rw [← hM.gradedOf_gradedPieceCongr hdeg, hM.gradedPieceCongr_gradedSymbol]; congr 1
  rw [PaperLib.Subgroup.IsStronglyCentralFiltration.gradedSymbol_eq_gradedSymbol_iff,
    (by ring : p * (m + 1) + n + 1 + 1 = p * (m + 1) + (n + 1) + 1)]
  have hxy : ⁅(x : G), (y : G)⁆ ∈ Subgroup.restrictedLowerPCentralSeries p G (m + n + 2) :=
    (by ring : m + 1 + (n + 1) = m + n + 2) ▸
      Subgroup.commutator_restrictedLowerPCentralSeries_le hp G (m + 1) (n + 1)
        (Subgroup.commutator_mem_commutator x.2 y.2)
  refine commutator_pow_eq_groupAdIter_mod hp hcomm hxy fun k _ ↦ ?_
  exact Subgroup.restrictedLowerPCentralSeries_antitone p G (by have h2 := hp.two_le; nlinarith)
    (Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp
      (groupAdIter_mem_restrictedLowerPCentralSeries hp x.2 y.2 (k + 1)))

/-- Automatic degree-range corollary: $[u^{[p]}, v] = \mathrm{ad}_u^p(v)$ for $(p-2)(m+1) \le n$. -/
theorem gradedBracketBilin_restrictedGradedPow_of_degree_bound {p : ℕ} (hp : p.Prime)
    (G : Type u) [Group G] (m n : ℕ) (hdeg : (p - 2) * (m + 1) ≤ n)
    (u : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece m)
    (v : (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G).GradedPiece n) :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
    ⁅hM.gradedOf (p * (m + 1) - 1) (restrictedGradedPow hp G m u), hM.gradedOf n v⁆ =
      iteratedLieBracket (hM.gradedOf m u) p (hM.gradedOf n v) := by
  refine gradedBracketBilin_restrictedGradedPow_of_abelian_commutator hp G m n ?_ u v
  refine (Subgroup.commutator_restrictedLowerPCentralSeries_le hp G (m + n + 2) (m + n +
    2)).trans ?_
  refine Subgroup.restrictedLowerPCentralSeries_antitone p G ?_
  have hmul : (p - 2) * (m + 1) + 2 * (m + 1) = p * (m + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hp.two_le]
  omega

/-- **Restricted lower $p$-central Lie bridge.** -/
theorem restrictedLowerPCentral_restrictedLieBridge {p : ℕ} (hp : p.Prime) (G : Type u) [Group G] :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries hp G
    (∀ k, (⊤ : Subgroup G).pLowerCentralSeries p k ≤
        Subgroup.restrictedLowerPCentralSeries p G (k + 1)) ∧
    ((⊤ : Subgroup G).pLowerCentralSeries p 1 = Subgroup.restrictedLowerPCentralSeries p G 2) ∧
    (∀ n (u : hM.GradedPiece n), p • u = 0) ∧
    (∀ n (x : Subgroup.restrictedLowerPCentralSeries p G (n + 1)),
      restrictedGradedPow hp G n (hM.gradedSymbol n x) =
        hM.gradedSymbol (p * (n + 1) - 1)
          ⟨(x : G) ^ p, (Nat.sub_add_cancel (Nat.mul_pos hp.pos (Nat.succ_pos n))) ▸
            Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp x.2⟩) ∧
    (∀ n, restrictedGradedPow hp G n 0 = 0) ∧
    (∀ n (k : ℕ) (u : hM.GradedPiece n),
      restrictedGradedPow hp G n (k • u) = k • restrictedGradedPow hp G n u) ∧
    (∀ n (u : hM.GradedPiece n),
      hM.gradedBracketBilin (p * (n + 1) - 1) n (restrictedGradedPow hp G n u) u = 0) ∧
    (∀ (x y z : hM.AssociatedGraded), ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) :=
  ⟨fun k ↦ pLowerCentralSeries_le_restrictedLowerPCentralSeries hp G k,
    pLowerCentralSeries_one_eq_restrictedLowerPCentralSeries_two hp G,
    fun n u ↦ restrictedGradedPiece_nsmul_prime_eq_zero hp G n u,
    fun n x ↦ restrictedGradedPow_gradedSymbol hp G n x,
    fun n ↦ restrictedGradedPow_zero hp G n,
    fun n k u ↦ restrictedGradedPow_nsmul hp G n k u,
    fun n u ↦ gradedBracketBilin_restrictedGradedPow_self hp G n u, fun x y z ↦ leibniz_lie x y z⟩

end RestrictedLowerPCentralBridge

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `freeProP_universalProperty_maximalProP`. -/
theorem freeProP_finTwo_universal_witness :
    let f : Fin 2 → Multiplicative (ZMod 2) :=
      fun i ↦ if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1
    let hP : TauCeti.IsProP 2 (Multiplicative (ZMod 2)) := by
      simpa [pow_one] using TauCeti.isProP_multiplicative_zmod_pow 2 1
    (∃! φ : TauCeti.freeProP 2 (Fin 2) →ₜ* Multiplicative (ZMod 2),
      ∀ x : Fin 2, φ (TauCeti.freeProP.of x) = f x) ∧
    TauCeti.freeProP.lift hP f (TauCeti.freeProP.of 0) ≠ 1 ∧
    TauCeti.freeProP.lift hP f (TauCeti.freeProP.of 1) = 1 := by
  intro f hP
  refine ⟨(freeProP_universalProperty_maximalProP hP f).1, ?_, ?_⟩
  · rw [TauCeti.freeProP.lift_of]; simp [f]
  · rw [TauCeti.freeProP.lift_of]; simp [f]

/-- Non-vacuity and sharpness witness on `DihedralGroup 4` at $p = 2$. -/
theorem dihedralFour_restrictedGradedPow_witness :
    let hM := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
      Nat.prime_two (DihedralGroup 4)
    let u : hM.GradedPiece 0 := hM.gradedSymbol 0 ⟨DihedralGroup.sr (0 : ZMod 4), by simp⟩
    let v : hM.GradedPiece 0 := hM.gradedSymbol 0 ⟨DihedralGroup.r (1 : ZMod 4), by simp⟩
    restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 v ≠ 0 ∧
      hM.gradedBracketBilin 0 0 u v ≠ 0 ∧
      restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 (u + v) =
        restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 u +
          restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 v +
          hM.gradedBracketBilin 0 0 u v ∧
      restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 (u + v) ≠
        restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 u +
          restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 v := by
  intro hM u v
  have hM3 : Subgroup.restrictedLowerPCentralSeries 2 (DihedralGroup 4) 3 = ⊥ :=
    DihedralGroup.restrictedLowerPCentralSeries_three_four_eq_bot
  have hv_ne : restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 v ≠ 0 := by
    intro hzero; rw [restrictedGradedPow_gradedSymbol, hM.gradedSymbol_eq_zero_iff] at hzero
    change DihedralGroup.r (1 : ZMod 4) ^ 2 ∈
      Subgroup.restrictedLowerPCentralSeries 2 (DihedralGroup 4) 3 at hzero
    rw [hM3, Subgroup.mem_bot] at hzero; exact absurd hzero (by decide)
  have hbr_ne : hM.gradedBracketBilin 0 0 u v ≠ 0 := by
    intro hzero; rw [hM.gradedBracketBilin_gradedSymbol, hM.gradedSymbol_eq_zero_iff] at hzero
    change ⁅DihedralGroup.sr (0 : ZMod 4), DihedralGroup.r (1 : ZMod 4)⁆ ∈
      Subgroup.restrictedLowerPCentralSeries 2 (DihedralGroup 4) 3 at hzero
    rw [hM3, Subgroup.mem_bot] at hzero; exact absurd hzero (by decide)
  have hadd :
      restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 (u + v) =
        restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 u +
          restrictedGradedPow Nat.prime_two (DihedralGroup 4) 0 v +
          hM.gradedBracketBilin 0 0 u v := by
    simpa [hM.gradedPieceCongr_rfl] using restrictedGradedPow_add_two (DihedralGroup 4) 0 u v
  refine ⟨hv_ne, hbr_ne, hadd, fun heq ↦ ?_⟩
  rw [hadd] at heq; exact hbr_ne (by simpa using add_left_cancel (heq.trans (add_zero _).symm))

/-- Non-vacuity witness for `gradedPieceEquiv` and `pLowerCentralGradedPow` on
`Multiplicative (ZMod (p ^ 2))`. -/
theorem zmodPow_gradedPieceEquiv_witness {p : ℕ} [Fact p.Prime] :
    let G := Multiplicative (ZMod (p ^ 2))
    let g : G := Multiplicative.ofAdd (1 : ZMod (p ^ 2))
    gradedPieceEquiv p G 0 (TauCeti.gradedMkZero p G g) ≠ 0 ∧
      pLowerCentralGradedPow p G 0
        (gradedPieceEquiv p G 0 (TauCeti.gradedMkZero p G g)) ≠ 0 := by
  intro G g
  have h1 : TauCeti.gradedPow p G 0 (TauCeti.gradedMkZero p G g) ≠ 0 := by
    simpa [G, g, TauCeti.gradedPowIter_succ, TauCeti.gradedPowIter_zero] using
      MulEquiv.gradedPowIter_gradedMkZero_ne_zero_multiplicative_zmod_pow
        (p := p) (n := 1) (H := G) (MulEquiv.refl G) (Fact.out : p.Prime).one_lt
  have h0 : TauCeti.gradedMkZero p G g ≠ 0 := fun hzero ↦
    h1 (by rw [hzero, TauCeti.gradedPow_zero])
  refine ⟨fun heq ↦ h0 ((gradedPieceEquiv p G 0).injective (by simpa using heq)), fun heq ↦ ?_⟩
  simp only [pLowerCentralGradedPow, AddEquiv.symm_apply_apply] at heq
  exact h1 ((gradedPieceEquiv p G 1).injective (by simpa using heq))

end Witnesses

end GroupTheory.SchreierProPInterop
