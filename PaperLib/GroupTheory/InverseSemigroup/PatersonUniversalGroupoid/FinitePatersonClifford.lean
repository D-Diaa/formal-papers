module

public import PaperLib.GroupTheory.InverseSemigroup.PatersonUniversalGroupoid.PatersonGermGroupoid
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Monoid

import PaperLib.Algebra.Group.InverseSemigroup
import PaperLib.GroupTheory.Semigroup.GreenRelations
import PaperLib.GroupTheory.Semigroup.StrongSemilattice
import PaperLib.Topology.CategoryTheory.Basic
import PaperLib.Topology.EtaleGroupoid.PartialAction
import PaperLib.Topology.EtaleGroupoid.GermGroupoid
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Basic.PEquiv
import Mathlib.Data.Set.Function
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Basic

/-!
# Finite Paterson Groupoids, Clifford's Characterization, and Sharpness Witnesses

This module specializes Paterson's universal groupoid $\mathcal{G}_u(S)$ to finite inverse
semigroups and establishes Clifford's structural and groupoid-isotropy characterization for
arbitrary inverse semigroups, proved under standard Lean axioms:

1. **Finite Paterson universal groupoids (`patersonTotalEquiv`)**: when `S` is finite, both the
   object space `PatersonGroupoid S` and the arrow space `Quiver.Total (PatersonGroupoid S)` are
   finite, discrete, compact, and Hausdorff. We construct the canonical bijection
   `patersonTotalEquiv S : Quiver.Total (PatersonGroupoid S) ≃ S` sending an arrow to its unique
   minimal germ representative at a principal character, together with the source/target formulas
   (`patersonTotalEquiv_left`, `patersonTotalEquiv_right`), inversion and composition laws
   (`patersonTotalEquiv_geomInv`, `patersonTotalEquiv_comp`, `patersonTotalEquiv_geomComp`), and
   the natural-order slice characterization (`mem_patersonSlice_iff_finite`,
   `symm_mem_patersonSlice_iff`).
2. **Clifford's theorem (`cliffordInverseSemigroup_semilatticeOfGroups`)**: for any inverse
   semigroup `S`, `Semigroup.IsCliffordSemigroup S` is equivalent to normality $x x^* = x^* x$,
   to $\mathcal{D} = \mathcal{H}$, to a `Semigroup.StrongSemilattice` decomposition into groups
   (via `strongSemilatticeMulEquivToGroupInverse`), and to pure isotropy of `PatersonGroupoid S`
   (`isCliffordSemigroup_iff_patersonGroupoid_isotropy`).
3. **Private non-vacuity and sharpness checks**:
   - `SymmetricInverseMonoid 2` gives a finite nontrivial non-Clifford inverse semigroup whose
     Paterson groupoid is ample with injective `patersonSliceHom` and non-isotropy arrows;
   - `Semigroup.StrongSemilattice` over `Bool` with fiber `Multiplicative (ZMod 2)` gives a
     finite nontrivial Clifford semigroup that is not a group and has a pure-isotropy ample
     Paterson groupoid with non-identity isotropy arrows.
-/

public section

namespace PaperLib.GroupTheory.SteinbergEilenbergWreath

open _root_.InverseSemigroup _root_.CategoryTheory Set Topology

universe u

/-! ### 1. Finite Paterson Universal Groupoid and Arrow-Semigroup Bijection -/

private lemma patersonAction_act_eq {S : Type u} [InverseSemigroup S] (s : S)
    (χ : FilterSpectrum S) (hχ : χ ∈ (patersonAction S).toPartialAction.dom s) :
    (patersonAction S).toPartialAction.act s χ hχ = patersonPartialHomeomorph S s χ :=
  FilterSpectrum.ext fun e ↦ by
    rw [patersonAction_act,
      patersonPartialHomeomorph_apply_eval (by rwa [← patersonAction_dom])]

private lemma patersonAction_act_principal_domIdem {S : Type u} [InverseSemigroup S] (s : S) :
    (patersonAction S).toPartialAction.act s (FilterSpectrum.principal (domIdem s)) (by
      rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]) =
    FilterSpectrum.principal (ranIdem s) :=
  (patersonAction_act_eq s _ _).trans (patersonPartialHomeomorph_principal_domIdem s)

private lemma germMk_principal_domIdem_inj {S : Type u} [InverseSemigroup S] :
    Function.Injective (fun s : S ↦
      (patersonAction S).toPartialAction.germMk s (FilterSpectrum.principal (domIdem s)) (by
        rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff])) := by
  intro a b h
  obtain ⟨hχ, r, hr_dom, hra, hrb⟩ := WeakPartialAction.germMk_eq_germMk_iff.mp h
  have hdom_ab : domIdem a = domIdem b :=
    FilterSpectrum.principal_injective (by simpa using hχ)
  have hdom_ar : domIdem a ≤ domIdem r := by
    rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff] at hr_dom
    exact hr_dom
  have hra_eq : r = a * (star r * r) := (naturalLE_iff.mp hra).trans (mul_assoc a _ _)
  have hrb_eq : r = b * (star r * r) := (naturalLE_iff.mp hrb).trans (mul_assoc b _ _)
  have hmul_a : (star r * r) * (star a * a) = star a * a := by
    rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents r)
      (star_mul_self_mem_idempotents a)]
    exact Semigroup.IdempotentPoset.le_iff_mul_eq_left.mp hdom_ar
  have ha : a = r * (star a * a) := by
    calc
      a = a * (star a * a) := (InverseSemigroup.mul_star_mul_self a).symm.trans (mul_assoc a _ _)
      _ = a * ((star r * r) * (star a * a)) := by rw [hmul_a]
      _ = r * (star a * a) := by rw [← mul_assoc, ← hra_eq]
  have hba : star a * a = star b * b := congrArg Semigroup.IdempotentPoset.val hdom_ab
  have hb : b = r * (star b * b) := by
    have hmul_b : (star r * r) * (star b * b) = star b * b := hba ▸ hmul_a
    calc
      b = b * (star b * b) := (InverseSemigroup.mul_star_mul_self b).symm.trans (mul_assoc b _ _)
      _ = b * ((star r * r) * (star b * b)) := by rw [hmul_b]
      _ = r * (star b * b) := by rw [← mul_assoc, ← hrb_eq]
  exact ha.trans (by rw [hba, ← hb])

section FinitePatersonObjectSpace

variable {S : Type u} [InverseSemigroup S] [Finite S]

/-- When `S` is finite, the object space `PatersonGroupoid S` is finite. -/
instance instFinitePatersonGroupoid : Finite (PatersonGroupoid S) :=
  Finite.of_equiv (FilterSpectrum S) (GermGroupoid.objEquiv _).symm

/-- When `S` is finite, the object space `PatersonGroupoid S` carries the discrete topology. -/
instance instDiscreteTopologyPatersonGroupoid : DiscreteTopology (PatersonGroupoid S) :=
  (GermGroupoid.objHomeomorph _).isEmbedding.discreteTopology

/-- When `S` is finite, the object space `PatersonGroupoid S` is compact. -/
instance instCompactSpacePatersonGroupoid : CompactSpace (PatersonGroupoid S) :=
  Finite.compactSpace

private lemma germMk_eq_principal_domIdem {s : S} {χ : FilterSpectrum S}
    (hχ : χ ∈ (patersonAction S).toPartialAction.dom s) :
    let e := (FilterSpectrum.principalEquiv S).symm χ
    (patersonAction S).toPartialAction.germMk s χ hχ =
      (patersonAction S).toPartialAction.germMk (s * e.val)
        (FilterSpectrum.principal (domIdem (s * e.val))) (by
          rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]) := by
  let θ := (patersonAction S).toPartialAction
  let e := (FilterSpectrum.principalEquiv S).symm χ
  have hχ_eq : χ = FilterSpectrum.principal e :=
    (FilterSpectrum.principal_principalEquiv_symm S χ).symm
  have he_le : e ≤ domIdem s := by
    rw [patersonAction_dom] at hχ
    rw [hχ_eq, FilterSpectrum.mem_cylinderSet_principal_iff] at hχ
    exact hχ
  have hdom_se : domIdem (s * e.val) = e := by
    ext
    simp only [val_domIdem, star_mul, star_eq_self_of_mem_idempotents e.isIdempotent]
    have hs := star_mul_self_mem_idempotents s
    calc
      e.val * star s * (s * e.val) = e.val * ((star s * s) * e.val) := by simp only [mul_assoc]
      _ = (e.val * e.val) * (star s * s) := by
        rw [InverseSemigroup.comm_of_idempotent hs e.isIdempotent]; simp only [mul_assoc]
      _ = e.val * (star s * s) := by rw [e.isIdempotent.eq]
      _ = e.val := Semigroup.IdempotentPoset.le_iff_mul_eq_left.mp he_le
  have hχ_se : χ ∈ θ.dom (s * e.val) := by
    rw [patersonAction_dom, hdom_se, hχ_eq, FilterSpectrum.mem_cylinderSet_principal_iff]
  have hle_se : NaturalLE (s * e.val) s :=
    (exists_mul_idempotent_iff (s * e.val) s).mp ⟨e.val, e.isIdempotent, rfl⟩
  have h1 : θ.germMk s χ hχ = θ.germMk (s * e.val) χ hχ_se :=
    (θ.germMk_eq_of_naturalLE hle_se hχ_se hχ).symm
  have h2 : θ.germMk (s * e.val) χ hχ_se =
      θ.germMk (s * e.val) (FilterSpectrum.principal (domIdem (s * e.val))) (by
        rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]) := by
    rw [WeakPartialAction.germMk_eq_germMk_iff]
    refine ⟨?_, s * e.val, hχ_se, NaturalLE.refl _, NaturalLE.refl _⟩
    rw [hχ_eq, hdom_se]
  exact h1.trans h2

end FinitePatersonObjectSpace

/-- Canonical bijection `Quiver.Total (PatersonGroupoid S) ≃ S` for finite `S`, whose inverse
sends `s` to the germ of `s` at the principal character `FilterSpectrum.principal (domIdem s)`. -/
noncomputable def patersonTotalEquiv (S : Type u) [InverseSemigroup S] [Finite S] :
    Quiver.Total (PatersonGroupoid S) ≃ S :=
  (Equiv.ofBijective
    (fun s : S ↦
      (GermGroupoid.totalEquiv (patersonAction S).toPartialAction).symm
        ((patersonAction S).toPartialAction.germMk s (FilterSpectrum.principal (domIdem s)) (by
          rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff])))
    ⟨fun _ _ h ↦ germMk_principal_domIdem_inj ((GermGroupoid.totalEquiv _).symm.injective h),
     fun a ↦ by
       obtain ⟨s, χ, hχ, hg⟩ :=
         (patersonAction S).toPartialAction.germMk_surjective (GermGroupoid.totalEquiv _ a)
       let e := (FilterSpectrum.principalEquiv S).symm χ
       refine ⟨s * e.val, ?_⟩
       apply (GermGroupoid.totalEquiv _).injective
       rw [(GermGroupoid.totalEquiv _).apply_symm_apply, ← hg]
       exact (germMk_eq_principal_domIdem hχ).symm⟩).symm

section FinitePatersonGroupoid

variable {S : Type u} [InverseSemigroup S] [Finite S]

/-- Inverse evaluation of `patersonTotalEquiv S` maps `s` to the germ of `s` at
`FilterSpectrum.principal (domIdem s)`. -/
theorem patersonTotalEquiv_symm_apply (s : S) :
    (patersonTotalEquiv S).symm s =
      (GermGroupoid.totalEquiv (patersonAction S).toPartialAction).symm
        ((patersonAction S).toPartialAction.germMk s (FilterSpectrum.principal (domIdem s)) (by
          rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff])) := by
  unfold patersonTotalEquiv
  rfl

/-- When `S` is finite, `Quiver.Total (PatersonGroupoid S)` is finite. -/
instance instFiniteTotalPatersonGroupoid : Finite (Quiver.Total (PatersonGroupoid S)) :=
  Finite.of_equiv S (patersonTotalEquiv S).symm

/-- When `S` is finite, `Quiver.Total (PatersonGroupoid S)` carries the discrete topology. -/
instance instDiscreteTopologyTotalPatersonGroupoid :
    DiscreteTopology (Quiver.Total (PatersonGroupoid S)) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  let θ := (patersonAction S).toPartialAction
  let s := patersonTotalEquiv S a
  have ha_eq : a = (patersonTotalEquiv S).symm s := ((patersonTotalEquiv S).symm_apply_apply a).symm
  have hsingle : ({a} : Set (Quiver.Total (PatersonGroupoid S))) =
      (GermGroupoid.totalEquiv θ).symm ''
        θ.basicGermSet s ({FilterSpectrum.principal (domIdem s)} : Set (FilterSpectrum S)) := by
    ext b
    simp only [Set.mem_singleton_iff, Set.mem_image, WeakPartialAction.mem_basicGermSet_iff]
    constructor
    · rintro rfl
      have hdom_s : FilterSpectrum.principal (domIdem s) ∈ θ.dom s := by
        rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]
      refine ⟨θ.germMk s (FilterSpectrum.principal (domIdem s)) hdom_s,
        ⟨_, rfl, hdom_s, rfl⟩, ?_⟩
      rw [← patersonTotalEquiv_symm_apply]
      exact ha_eq.symm
    · rintro ⟨_, ⟨χ, rfl, hχ, rfl⟩, rfl⟩
      rw [← patersonTotalEquiv_symm_apply]
      exact ha_eq.symm
  rw [hsingle]
  have hsub : ({FilterSpectrum.principal (domIdem s)} : Set (FilterSpectrum S)) ⊆ θ.dom s := by
    intro χ hχ
    rw [Set.mem_singleton_iff] at hχ
    rw [hχ, patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]
  change IsOpen ((GermGroupoid.totalHomeomorph θ).symm ''
    θ.basicGermSet s ({FilterSpectrum.principal (domIdem s)} : Set (FilterSpectrum S)))
  rw [(GermGroupoid.totalHomeomorph θ).symm.isOpen_image]
  exact θ.isTopologicalBasis_germBasis.isOpen
    ⟨s, {FilterSpectrum.principal (domIdem s)}, isOpen_discrete _, hsub, rfl⟩

/-- When `S` is finite, `Quiver.Total (PatersonGroupoid S)` is Hausdorff. -/
instance instT2SpaceTotalPatersonGroupoid : T2Space (Quiver.Total (PatersonGroupoid S)) :=
  inferInstance

/-- Source object of `(patersonTotalEquiv S).symm s` is
`⟨FilterSpectrum.principal (domIdem s)⟩`. -/
@[simp, grind =]
theorem patersonTotalEquiv_symm_left (s : S) :
    ((patersonTotalEquiv S).symm s).left = ⟨FilterSpectrum.principal (domIdem s)⟩ := by
  rw [patersonTotalEquiv_symm_apply, GermGroupoid.totalEquiv_symm_left,
    WeakPartialAction.germSource_mk]

/-- Target object of `(patersonTotalEquiv S).symm s` is
`⟨FilterSpectrum.principal (ranIdem s)⟩`. -/
@[simp, grind =]
theorem patersonTotalEquiv_symm_right (s : S) :
    ((patersonTotalEquiv S).symm s).right = ⟨FilterSpectrum.principal (ranIdem s)⟩ := by
  rw [patersonTotalEquiv_symm_apply, GermGroupoid.totalEquiv_symm_right,
    WeakPartialAction.germTarget_mk]
  congr 1
  exact patersonAction_act_principal_domIdem s

/-- Source object formula for an arrow in `Quiver.Total (PatersonGroupoid S)` via
`patersonTotalEquiv`. -/
theorem patersonTotalEquiv_left (a : Quiver.Total (PatersonGroupoid S)) :
    a.left = ⟨FilterSpectrum.principal (domIdem (patersonTotalEquiv S a))⟩ := by
  conv_lhs => rw [← (patersonTotalEquiv S).symm_apply_apply a]
  exact patersonTotalEquiv_symm_left (patersonTotalEquiv S a)

/-- Target object formula for an arrow in `Quiver.Total (PatersonGroupoid S)` via
`patersonTotalEquiv`. -/
theorem patersonTotalEquiv_right (a : Quiver.Total (PatersonGroupoid S)) :
    a.right = ⟨FilterSpectrum.principal (ranIdem (patersonTotalEquiv S a))⟩ := by
  conv_lhs => rw [← (patersonTotalEquiv S).symm_apply_apply a]
  exact patersonTotalEquiv_symm_right (patersonTotalEquiv S a)

/-- Arrow inversion under `patersonTotalEquiv` corresponds to `star`. -/
@[simp, grind =]
theorem patersonTotalEquiv_geomInv (a : Quiver.Total (PatersonGroupoid S)) :
    patersonTotalEquiv S a.geomInv = star (patersonTotalEquiv S a) := by
  set s := patersonTotalEquiv S a
  have ha : a = (patersonTotalEquiv S).symm s := ((patersonTotalEquiv S).symm_apply_apply a).symm
  rw [ha]
  refine (patersonTotalEquiv S).eq_symm_apply.mp ?_
  apply (GermGroupoid.totalEquiv _).injective
  rw [GermGroupoid.totalEquiv_geomInv, patersonTotalEquiv_symm_apply,
    patersonTotalEquiv_symm_apply, (GermGroupoid.totalEquiv _).apply_symm_apply,
    (GermGroupoid.totalEquiv _).apply_symm_apply, WeakPartialAction.germInv_mk]
  congr 1
  · rw [patersonAction_act_principal_domIdem, domIdem_star]

/-- Inverse arrow of `(patersonTotalEquiv S).symm s` is `(patersonTotalEquiv S).symm (star s)`. -/
theorem patersonTotalEquiv_symm_geomInv (s : S) :
    ((patersonTotalEquiv S).symm s).geomInv = (patersonTotalEquiv S).symm (star s) :=
  (patersonTotalEquiv S).injective (by simp)

/-- Categorical composition under `patersonTotalEquiv` reverses order:
`patersonTotalEquiv S (a.comp b h) = patersonTotalEquiv S b * patersonTotalEquiv S a`. -/
@[simp, grind =]
theorem patersonTotalEquiv_comp (a b : Quiver.Total (PatersonGroupoid S)) (h : a.right = b.left) :
    patersonTotalEquiv S (a.comp b h) = patersonTotalEquiv S b * patersonTotalEquiv S a := by
  set s := patersonTotalEquiv S a
  set t := patersonTotalEquiv S b
  have ha : a = (patersonTotalEquiv S).symm s := ((patersonTotalEquiv S).symm_apply_apply a).symm
  have hb : b = (patersonTotalEquiv S).symm t := ((patersonTotalEquiv S).symm_apply_apply b).symm
  have hst_idem : domIdem t = ranIdem s := by
    have h1 : (⟨FilterSpectrum.principal (ranIdem s)⟩ : PatersonGroupoid S) =
        ⟨FilterSpectrum.principal (domIdem t)⟩ := by
      rw [← patersonTotalEquiv_symm_right s, ← patersonTotalEquiv_symm_left t, ← ha, ← hb, h]
    exact FilterSpectrum.principal_injective (congrArg GermGroupoid.toObj h1).symm
  refine (patersonTotalEquiv S).eq_symm_apply.mp ?_
  apply (GermGroupoid.totalEquiv _).injective
  rw [GermGroupoid.totalEquiv_comp]
  have h1 : GermGroupoid.totalEquiv _ a =
      (patersonAction S).toPartialAction.germMk s (FilterSpectrum.principal (domIdem s)) (by
        rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]) := by
    rw [ha, patersonTotalEquiv_symm_apply, (GermGroupoid.totalEquiv _).apply_symm_apply]
  have h2 : GermGroupoid.totalEquiv _ b =
      (patersonAction S).toPartialAction.germMk t (FilterSpectrum.principal (domIdem t)) (by
        rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]) := by
    rw [hb, patersonTotalEquiv_symm_apply, (GermGroupoid.totalEquiv _).apply_symm_apply]
  have hact : (patersonAction S).toPartialAction.act s
      (FilterSpectrum.principal (domIdem s)) (by
        rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]) =
      FilterSpectrum.principal (ranIdem s) :=
    patersonAction_act_principal_domIdem s
  have h3 : (patersonAction S).toPartialAction.germMk t (FilterSpectrum.principal (domIdem t))
      (by rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]) =
      (patersonAction S).toPartialAction.germMk t
        ((patersonAction S).toPartialAction.act s (FilterSpectrum.principal (domIdem s)) _) (by
          rw [patersonAction_dom, hact, ← hst_idem,
            FilterSpectrum.mem_cylinderSet_principal_iff]) := by
    congr 1
    rw [hact, ← hst_idem]
  refine ((patersonAction S).toPartialAction.germComp_congr (h2.trans h3) h1 _ (by simp)).trans ?_
  rw [(patersonAction S).toPartialAction.germComp_mk, patersonTotalEquiv_symm_apply,
    (GermGroupoid.totalEquiv _).apply_symm_apply]
  congr 1
  · rw [domIdem_mul_of_dom_eq_ran hst_idem]

/-- Geometric composition under `patersonTotalEquiv` matches semigroup multiplication:
`patersonTotalEquiv S (Quiver.Total.geomComp h) =
  patersonTotalEquiv S a * patersonTotalEquiv S b`. -/
@[simp, grind =]
theorem patersonTotalEquiv_geomComp {a b : Quiver.Total (PatersonGroupoid S)}
    (h : a.left = b.right) :
    patersonTotalEquiv S (Quiver.Total.geomComp h) =
      patersonTotalEquiv S a * patersonTotalEquiv S b := by
  rw [Quiver.Total.geomComp_def, patersonTotalEquiv_comp]

/-- Membership in `patersonSlice S s` for finite `S` is the natural partial order
`NaturalLE (patersonTotalEquiv S a) s`. -/
@[simp, grind =]
theorem mem_patersonSlice_iff_finite {s : S} {a : Quiver.Total (PatersonGroupoid S)} :
    a ∈ patersonSlice S s ↔ NaturalLE (patersonTotalEquiv S a) s := by
  let θ := (patersonAction S).toPartialAction
  set t := patersonTotalEquiv S a
  have ha : a = (patersonTotalEquiv S).symm t := ((patersonTotalEquiv S).symm_apply_apply a).symm
  rw [ha, mem_patersonSlice_iff, patersonTotalEquiv_symm_apply,
    (GermGroupoid.totalEquiv _).apply_symm_apply]
  constructor
  · rintro ⟨χ, _, _, h_eq⟩
    obtain ⟨hχ_eq, r, hdomr, hrs, hrt⟩ := WeakPartialAction.germMk_eq_germMk_iff.mp h_eq
    have hdom_tr : domIdem t ≤ domIdem r := by
      rw [hχ_eq, patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff] at hdomr
      exact hdomr
    have hrt_eq : r = t * (star r * r) := (naturalLE_iff.mp hrt).trans (mul_assoc t _ _)
    have hrs_eq : r = s * (star r * r) := (naturalLE_iff.mp hrs).trans (mul_assoc s _ _)
    have hmul_rt : (star r * r) * (star t * t) = star t * t := by
      rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents r)
        (star_mul_self_mem_idempotents t)]
      exact Semigroup.IdempotentPoset.le_iff_mul_eq_left.mp hdom_tr
    rw [naturalLE_iff]
    calc
      t = t * (star t * t) := (InverseSemigroup.mul_star_mul_self t).symm.trans (mul_assoc t _ _)
      _ = t * ((star r * r) * (star t * t)) := by rw [hmul_rt]
      _ = r * (star t * t) := by rw [← mul_assoc, ← hrt_eq]
      _ = (s * (star r * r)) * (star t * t) := congrArg (· * (star t * t)) hrs_eq
      _ = s * ((star r * r) * (star t * t)) := mul_assoc _ _ _
      _ = s * star t * t := by rw [hmul_rt, mul_assoc]
  · intro hts
    have hdom_ts : FilterSpectrum.principal (domIdem t) ∈ θ.dom s := by
      rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]
      exact domIdem_mono hts
    exact ⟨_, hdom_ts, hdom_ts,
      (θ.germMk_eq_of_naturalLE hts _ hdom_ts).symm⟩

/-- Inverse evaluation of `mem_patersonSlice_iff_finite` on `(patersonTotalEquiv S).symm t`. -/
theorem symm_mem_patersonSlice_iff {s t : S} :
    (patersonTotalEquiv S).symm t ∈ patersonSlice S s ↔ NaturalLE t s := by
  simp

end FinitePatersonGroupoid

/-! ### 2. Clifford's Semilattice-of-Groups Theorem and Sharpness Witnesses -/

section CliffordTheorem

/-- An inverse semigroup `S` is a Clifford semigroup (`Semigroup.IsCliffordSemigroup S`) if and
only if every arrow in `PatersonGroupoid S` is an isotropy arrow (`a.left = a.right`). -/
theorem isCliffordSemigroup_iff_patersonGroupoid_isotropy (S : Type u) [InverseSemigroup S] :
    Semigroup.IsCliffordSemigroup S ↔
      ∀ a : Quiver.Total (PatersonGroupoid S), a.left = a.right := by
  constructor
  · intro hC a
    let θ := (patersonAction S).toPartialAction
    obtain ⟨s, χ, hχ, ha⟩ := θ.germMk_surjective (GermGroupoid.totalEquiv θ a)
    have hleft : a.left.toObj = χ :=
      (GermGroupoid.germSource_totalEquiv θ a).symm.trans (by rw [← ha]; rfl)
    have hright : a.right.toObj = θ.act s χ hχ :=
      (GermGroupoid.germTarget_totalEquiv θ a).symm.trans (by rw [← ha]; rfl)
    apply GermGroupoid.ext
    rw [hleft, hright]
    refine FilterSpectrum.ext fun e ↦ ?_
    rw [patersonAction_act]
    have hconj : conjIdem s e = domIdem s ⊓ e := by
      ext
      simp only [val_conjIdem, Semigroup.IdempotentPoset.val_inf, val_domIdem]
      rw [mul_assoc, hC e.val e.isIdempotent s, ← mul_assoc]
    rw [hconj, χ.map_inf]
    rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_iff] at hχ
    rw [hχ, Bool.true_and]
  · intro hiso
    refine ((Semigroup.isCliffordSemigroup_tfae S).out 1 2 :
      Semigroup.IsCliffordSemigroup S ↔ ∀ x : S, x * star x = star x * x).mpr fun x ↦ ?_
    let θ := (patersonAction S).toPartialAction
    have hsub : ∀ s : S, domIdem s ≤ ranIdem s := fun s ↦ by
      let χ : FilterSpectrum S := FilterSpectrum.principal (domIdem s)
      have hχ : χ ∈ θ.dom s := by
        rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]
      let a : Quiver.Total (PatersonGroupoid S) :=
        (GermGroupoid.totalEquiv θ).symm (θ.germMk s χ hχ)
      have hlr : a.left.toObj = a.right.toObj := congrArg GermGroupoid.toObj (hiso a)
      have hl : a.left.toObj = χ :=
        (GermGroupoid.germSource_totalEquiv θ a).symm.trans
          (by rw [(GermGroupoid.totalEquiv θ).apply_symm_apply]; rfl)
      have hr : a.right.toObj = patersonPartialHomeomorph S s χ := by
        have ht := (GermGroupoid.germTarget_totalEquiv θ a).symm.trans
          (congrArg θ.germTarget ((GermGroupoid.totalEquiv θ).apply_symm_apply _))
        rw [θ.germTarget_mk] at ht
        exact ht.trans (patersonAction_act_eq s χ hχ)
      have hmem : χ ∈ FilterSpectrum.cylinderSet (ranIdem s) := by
        rw [← hl, hlr, hr]
        exact (patersonPartialHomeomorph S s).map_source
          (by rwa [patersonPartialHomeomorph_source, ← patersonAction_dom])
      exact FilterSpectrum.mem_cylinderSet_principal_iff.mp hmem
    have h1 : domIdem x ≤ ranIdem x := hsub x
    have h2 : ranIdem x ≤ domIdem x := by
      simpa only [domIdem_star, ranIdem_star] using hsub (star x)
    exact (congrArg Semigroup.IdempotentPoset.val (le_antisymm h1 h2)).symm

/-- Canonical isomorphism between `Semigroup.StrongSemilattice B` and
`Semigroup.StrongSemilattice B.toGroupInverse` for a bundle `B` of groups. -/
def strongSemilatticeMulEquivToGroupInverse {Y : Type u} [SemilatticeInf Y] {G : Y → Type u}
    [∀ y, Group (G y)] (B : Semigroup.StrongSemilatticeBundle Y G) :
    Semigroup.StrongSemilattice B ≃* Semigroup.StrongSemilattice B.toGroupInverse where
  toFun x := ⟨x.idx, ⟨x.val⟩⟩
  invFun x := ⟨x.idx, x.val.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `strongSemilatticeMulEquivToGroupInverse` on `x`. -/
@[simp, grind =]
theorem strongSemilatticeMulEquivToGroupInverse_apply {Y : Type u} [SemilatticeInf Y]
    {G : Y → Type u} [∀ y, Group (G y)] (B : Semigroup.StrongSemilatticeBundle Y G)
    (x : Semigroup.StrongSemilattice B) :
    strongSemilatticeMulEquivToGroupInverse B x = ⟨x.idx, ⟨x.val⟩⟩ := by
  unfold strongSemilatticeMulEquivToGroupInverse
  rfl

/-- Inverse evaluation of `strongSemilatticeMulEquivToGroupInverse` on `x`. -/
@[simp, grind =]
theorem strongSemilatticeMulEquivToGroupInverse_symm_apply {Y : Type u} [SemilatticeInf Y]
    {G : Y → Type u} [∀ y, Group (G y)] (B : Semigroup.StrongSemilatticeBundle Y G)
    (x : Semigroup.StrongSemilattice B.toGroupInverse) :
    (strongSemilatticeMulEquivToGroupInverse B).symm x = ⟨x.idx, x.val.val⟩ := by
  unfold strongSemilatticeMulEquivToGroupInverse
  rfl

/-- Conversely, every strong semilattice of groups `Semigroup.StrongSemilattice B.toGroupInverse`
is a Clifford semigroup. -/
theorem strongSemilattice_toGroupInverse_isCliffordSemigroup {Y : Type u} [SemilatticeInf Y]
    {G : Y → Type u} [∀ y, Group (G y)] (B : Semigroup.StrongSemilatticeBundle Y G) :
    Semigroup.IsCliffordSemigroup (Semigroup.StrongSemilattice B.toGroupInverse) :=
  Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B

/-- **Clifford's strong-semilattice-of-groups theorem**: for an inverse semigroup `S : Type u`,
`Semigroup.IsCliffordSemigroup S` is equivalent to normality $x x^* = x^* x$, to $\mathcal{D} =
\mathcal{H}$, to admitting a `Semigroup.StrongSemilattice` decomposition of groups, and to pure
isotropy of Paterson's universal groupoid `PatersonGroupoid S`. -/
theorem cliffordInverseSemigroup_semilatticeOfGroups (S : Type u) [InverseSemigroup S] :
    (Semigroup.IsCliffordSemigroup S ↔ ∀ x : S, x * star x = star x * x) ∧
    (Semigroup.IsCliffordSemigroup S ↔ ∀ a b : S, Semigroup.GreenD a b ↔ Semigroup.GreenH a b) ∧
    (Semigroup.IsCliffordSemigroup S ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (G : Y → Type u) (_ : ∀ y, Group (G y))
        (B : Semigroup.StrongSemilatticeBundle Y G),
        Nonempty (S ≃* Semigroup.StrongSemilattice B.toGroupInverse)) ∧
    (Semigroup.IsCliffordSemigroup S ↔
      ∀ a : Quiver.Total (PatersonGroupoid S), a.left = a.right) := by
  refine ⟨(Semigroup.isCliffordSemigroup_tfae S).out 1 2,
    (Semigroup.isCliffordSemigroup_tfae S).out 1 4, ⟨fun hC ↦ ?_, ?_⟩,
    isCliffordSemigroup_iff_patersonGroupoid_isotropy S⟩
  · exact ⟨Semigroup.IdempotentPoset S, inferInstance, Semigroup.IdempotentPoset.MaximalSubgroup,
      inferInstance, hC.strongBundle,
      ⟨hC.mulEquivStrongSemilattice.trans (strongSemilatticeMulEquivToGroupInverse _)⟩⟩
  · rintro ⟨Y, _, G, _, B, ⟨e⟩⟩
    exact (Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B).of_mulEquiv e.symm

end CliffordTheorem

section Witnesses

/-- Concrete `[Nontrivial]` and sharpness witness on `SymmetricInverseMonoid 2`: it is a
nontrivial finite inverse semigroup whose Paterson universal groupoid is ample, whose slice
homomorphism `patersonSliceHom` is injective, which is NOT a Clifford semigroup, and whose
Paterson groupoid has non-isotropy arrows. -/
private theorem symmetricInverseMonoid_two_paterson_witness :
    Nontrivial (SymmetricInverseMonoid 2) ∧
    Finite (SymmetricInverseMonoid 2) ∧
    PaperLib.CategoryTheory.IsAmpleGroupoid (PatersonGroupoid (SymmetricInverseMonoid 2)) ∧
    Function.Injective (patersonSliceHom (SymmetricInverseMonoid 2)) ∧
    ¬ Semigroup.IsCliffordSemigroup (SymmetricInverseMonoid 2) ∧
    ∃ a : Quiver.Total (PatersonGroupoid (SymmetricInverseMonoid 2)), a.left ≠ a.right := by
  refine ⟨inferInstance, inferInstance, inferInstance, patersonSliceBisection_injective _, ?_, ?_⟩
  · intro hC
    have hnorm := ((cliffordInverseSemigroup_semilatticeOfGroups _).1.mp hC)
      (⟨PEquiv.single (0 : Fin 2) 1⟩ : SymmetricInverseMonoid 2)
    have h0 : (0 : Fin 2) ∈
        ((⟨PEquiv.single (0 : Fin 2) 1⟩ : SymmetricInverseMonoid 2) *
          star ⟨PEquiv.single (0 : Fin 2) 1⟩).dom := by
      rw [SymmetricInverseMonoid.mul_star_self_eq_partialId_dom,
        SymmetricInverseMonoid.dom_partialId, SymmetricInverseMonoid.mem_dom_iff]
      exact ⟨1, (PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩⟩
    rw [hnorm, SymmetricInverseMonoid.star_mul_self_eq_partialId_ran,
      SymmetricInverseMonoid.dom_partialId, SymmetricInverseMonoid.mem_ran_iff] at h0
    obtain ⟨x, hx⟩ := h0
    exact absurd ((PEquiv.mem_single_iff x 0 0 1).mp hx).2 (by decide)
  · let α : SymmetricInverseMonoid 2 := ⟨PEquiv.single 0 1⟩
    refine ⟨(patersonTotalEquiv _).symm α, fun h ↦ ?_⟩
    have hl : (domIdem α).val = (ranIdem α).val := by
      have hobj := congrArg GermGroupoid.toObj h
      rw [patersonTotalEquiv_symm_left, patersonTotalEquiv_symm_right] at hobj
      exact congrArg Semigroup.IdempotentPoset.val (FilterSpectrum.principal_injective hobj)
    have h0 : (0 : Fin 2) ∈ (ranIdem α).val.dom := by
      rw [val_ranIdem, SymmetricInverseMonoid.mul_star_self_eq_partialId_dom,
        SymmetricInverseMonoid.dom_partialId, SymmetricInverseMonoid.mem_dom_iff]
      exact ⟨1, (PEquiv.mem_single_iff 0 0 1 1).mpr ⟨rfl, rfl⟩⟩
    rw [← hl, val_domIdem, SymmetricInverseMonoid.star_mul_self_eq_partialId_ran,
      SymmetricInverseMonoid.dom_partialId, SymmetricInverseMonoid.mem_ran_iff] at h0
    obtain ⟨x, hx⟩ := h0
    exact absurd ((PEquiv.mem_single_iff x 0 0 1).mp hx).2 (by decide)

/-- Concrete `[Nontrivial]` finite Clifford semigroup witness built via
`Semigroup.StrongSemilattice` over `Bool` with fiber group `Multiplicative (ZMod 2)`: it is
nontrivial, finite, Clifford, not a group, has an ample pure-isotropy Paterson universal groupoid
with injective slice representation, and admits a non-identity isotropy arrow. -/
private theorem strongSemilattice_bool_zmod2_paterson_witness :
    let B := Semigroup.StrongSemilatticeBundle.const Bool (Multiplicative (ZMod 2))
    let S := Semigroup.StrongSemilattice B.toGroupInverse
    Nontrivial S ∧
    Finite S ∧
    Semigroup.IsCliffordSemigroup S ∧
    (¬ ∃ G : Group S, G.toSemigroup = (inferInstance : Semigroup S)) ∧
    PaperLib.CategoryTheory.IsAmpleGroupoid (PatersonGroupoid S) ∧
    Function.Injective (patersonSliceHom S) ∧
    (∀ a : Quiver.Total (PatersonGroupoid S), a.left = a.right) ∧
    ∃ a : Quiver.Total (PatersonGroupoid S), a.left = a.right ∧ a ≠ Quiver.Total.unit a.left := by
  intro B S
  have hNontriv : Nontrivial S :=
    ⟨⟨⟨false, ⟨1⟩⟩, ⟨true, ⟨1⟩⟩,
      fun h ↦ Bool.false_ne_true (congrArg Semigroup.StrongSemilattice.idx h)⟩⟩
  have hFin : Finite S := by
    let e : S ≃ Bool × Multiplicative (ZMod 2) :=
      { toFun := fun x ↦ (x.idx, x.val.val)
        invFun := fun p ↦ ⟨p.1, ⟨p.2⟩⟩
        left_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact Finite.of_equiv (Bool × Multiplicative (ZMod 2)) e.symm
  have hClif : Semigroup.IsCliffordSemigroup S :=
    strongSemilattice_toGroupInverse_isCliffordSemigroup B
  have hNotGrp : ¬ ∃ G : Group S, G.toSemigroup = (inferInstance : Semigroup S) := by
    rintro ⟨G, hG⟩
    have hm : ∀ x y : S, G.toMul.mul x y = x * y :=
      fun x y ↦ congrArg (fun sg : Semigroup S ↦ sg.toMul.mul x y) hG
    have hid : ∀ e : S, e * e = e → e = G.toOne.one := fun e he ↦ by
      have hi : G.toMul.mul (G.toInv.inv e) e = G.toOne.one := @inv_mul_cancel _ G e
      calc
        e = G.toMul.mul G.toOne.one e := (@one_mul _ G.toMulOneClass e).symm
        _ = G.toMul.mul (G.toInv.inv e) (G.toMul.mul e e) := by
          rw [← hi]; exact @mul_assoc _ G.toSemigroup _ _ _
        _ = G.toOne.one := by rw [(hm e e).trans he, hi]
    have hf : (⟨false, ⟨1⟩⟩ : S) * ⟨false, ⟨1⟩⟩ = ⟨false, ⟨1⟩⟩ := by
      rw [Semigroup.StrongSemilattice.mk_mul_mk]; rfl
    have ht : (⟨true, ⟨1⟩⟩ : S) * ⟨true, ⟨1⟩⟩ = ⟨true, ⟨1⟩⟩ := by
      rw [Semigroup.StrongSemilattice.mk_mul_mk]; rfl
    exact Bool.false_ne_true
      (congrArg Semigroup.StrongSemilattice.idx ((hid _ hf).trans (hid _ ht).symm))
  have hiso : ∀ a : Quiver.Total (PatersonGroupoid S), a.left = a.right :=
    (isCliffordSemigroup_iff_patersonGroupoid_isotropy S).mp hClif
  refine ⟨hNontriv, hFin, hClif, hNotGrp, inferInstance, patersonSliceBisection_injective S, hiso,
    ?_⟩
  let g : S := ⟨true, ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩⟩
  let a : Quiver.Total (PatersonGroupoid S) := (patersonTotalEquiv S).symm g
  refine ⟨a, hiso a, fun hunit ↦ ?_⟩
  have h1 : patersonTotalEquiv S a = g := (patersonTotalEquiv S).apply_symm_apply g
  have h2 : patersonTotalEquiv S (Quiver.Total.unit a.left) =
      ⟨true, ⟨(1 : Multiplicative (ZMod 2))⟩⟩ := by
    have hunit_eq : Quiver.Total.unit a.left = (patersonTotalEquiv S).symm ⟨true, ⟨1⟩⟩ := by
      apply (GermGroupoid.totalEquiv _).injective
      rw [GermGroupoid.totalEquiv_unit, patersonTotalEquiv_symm_apply,
        (GermGroupoid.totalEquiv _).apply_symm_apply]
      have hidem : (⟨true, ⟨(1 : Multiplicative (ZMod 2))⟩⟩ : S) ∈ idempotents S := by
        rw [mem_idempotents_iff, Semigroup.StrongSemilattice.mk_mul_mk]; rfl
      have hdom_g : domIdem g = ⟨⟨true, ⟨1⟩⟩, hidem⟩ := by
        refine Semigroup.IdempotentPoset.ext (Semigroup.StrongSemilattice.ext rfl (heq_of_eq ?_))
        change (star (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ :
          Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2))) *
          ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩) = ⟨1⟩
        exact inv_mul_cancel (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ :
          Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 2)))
      have hdom_id : domIdem (⟨true, ⟨(1 : Multiplicative (ZMod 2))⟩⟩ : S) =
          ⟨⟨true, ⟨1⟩⟩, hidem⟩ :=
        domIdem_of_idempotent (⟨⟨true, ⟨1⟩⟩, hidem⟩ : Semigroup.IdempotentPoset S)
      have hl : a.left.toObj = FilterSpectrum.principal (domIdem g) :=
        congrArg GermGroupoid.toObj (patersonTotalEquiv_symm_left g)
      rw [hl, hdom_g]
      have heq := (patersonAction S).toPartialAction.germUnit_eq_germMk_of_mem_idempotents hidem (by
        rw [patersonAction_dom, hdom_id, FilterSpectrum.mem_cylinderSet_principal_iff])
      refine heq.trans ?_
      simp_rw [hdom_id]
    rw [hunit_eq, (patersonTotalEquiv S).apply_symm_apply]
  have hgeq : g = ⟨true, ⟨(1 : Multiplicative (ZMod 2))⟩⟩ := by
    rw [← h1, hunit, h2]
  have hval : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
    congrArg (fun x : S ↦ x.val.val) hgeq
  exact one_ne_zero (Multiplicative.ofAdd.injective hval)

end Witnesses

end PaperLib.GroupTheory.SteinbergEilenbergWreath
