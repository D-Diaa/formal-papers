module

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import Mathlib.Algebra.Lie.Abelian

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Lie.TransferInstance
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Small.Basic
import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
import TauCeti.Algebra.Lie.Quotient

/-!
# Capability and the Epicenter of a Lie Algebra

This module defines capability `LieAlgebra.IsCapable` and the epicenter `LieAlgebra.epicenter` of
a Lie algebra `L` over a field `k`, proves that `epicenter k L` lies in `center k L` and in the
image of the center of every central extension `q : E →ₗ⁅k⁆ L`, characterizes `epicenter k L`
as the unique smallest central ideal `K` with capable quotient `L ⧸ K` when `L` is
finite-dimensional, and deduces the capability criterion `IsCapable k L ↔ epicenter k L = ⊥`.

## Main declarations

* `LieAlgebra.IsCapable`, `LieAlgebra.isCapable_iff`: capability of a `k`-Lie algebra `L` as
  isomorphism to `E ⧸ center k E` for a finite-dimensional `k`-Lie algebra `E`.
* `LieAlgebra.epicenter`, `LieAlgebra.mem_epicenter_iff`, `LieAlgebra.epicenter_le_center`,
  `LieAlgebra.mem_epicenter_iff_forall_twoCocycle`: the epicenter `Z*(L)` and its cocycle
  annihilator characterization.
* `LieAlgebra.epicenter_le_map_center_of_isCentralExtension`: containment of `epicenter k L` in
  `(center k E).map q` for every central extension `q : E →ₗ⁅k⁆ L`.
* `LieAlgebra.isCapable_quotient_epicenter`, `LieAlgebra.epicenter_le_of_isCapable_quotient`,
  `LieAlgebra.isCapable_iff_epicenter_eq_bot`: minimality of `epicenter k L` among central
  ideals with capable quotient (for finite-dimensional `L`) and the capability criterion.
-/

public section

universe uR uL

namespace LieAlgebra

section CapabilityAndEpicenter

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]

/-- A Lie algebra `L` over a field `k` is **capable** if there exists a finite-dimensional
`k`-Lie algebra `E` in the same universe such that `L ≃ₗ⁅k⁆ E ⧸ center k E`. -/
def IsCapable : Prop :=
  ∃ (E : Type uL) (_ : LieRing E) (_ : LieAlgebra k E) (_ : FiniteDimensional k E),
    Nonempty (L ≃ₗ⁅k⁆ E ⧸ center k E)

/-- Unfolding of `LieAlgebra.IsCapable k L` as existence of a finite-dimensional central quotient
presentation `L ≃ₗ⁅k⁆ E ⧸ center k E`. -/
theorem isCapable_iff :
    IsCapable k L ↔
      ∃ (E : Type uL) (_ : LieRing E) (_ : LieAlgebra k E) (_ : FiniteDimensional k E),
        Nonempty (L ≃ₗ⁅k⁆ E ⧸ center k E) := by
  rfl

/-- The **epicenter** `Z*(L)` of a `k`-Lie algebra `L`: the ideal of all `z ∈ center k L`
annihilated by every alternating `2`-cocycle `α ∈ twoCocycle k L (TrivialLieModule k L k)`. -/
def epicenter : LieIdeal k L where
  carrier := {z : L | z ∈ center k L ∧
    ∀ α : LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k), ∀ y : L, α.1 z y = 0}
  add_mem' {a b} ha hb := ⟨(center k L).add_mem ha.1 hb.1, fun α y ↦ by
    change α.1 (a + b) y = 0
    rw [map_add, LinearMap.add_apply, ha.2 α y, hb.2 α y, add_zero]⟩
  zero_mem' := ⟨(center k L).zero_mem, fun α y ↦ by simp⟩
  smul_mem' r {a} ha := ⟨(center k L).smul_mem r ha.1, fun α y ↦ by
    change α.1 (r • a) y = 0
    rw [map_smul, LinearMap.smul_apply, ha.2 α y, smul_zero]⟩
  lie_mem {x a} ha := by
    have h0 : ⁅x, a⁆ = 0 := (LieModule.mem_maxTrivSubmodule k L L _).mp ha.1 x
    rw [h0]
    exact ⟨(center k L).zero_mem, fun α y ↦ by simp⟩

/-- Membership in `LieAlgebra.epicenter k L`. -/
@[simp, grind =]
theorem mem_epicenter_iff {z : L} :
    z ∈ epicenter k L ↔
      z ∈ center k L ∧
        ∀ α : LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k), ∀ y : L,
          α.1 z y = 0 := by
  rfl

/-- The epicenter is contained in the center: `epicenter k L ≤ center k L`. -/
theorem epicenter_le_center : epicenter k L ≤ center k L := fun _ h ↦ h.1

/-- An element `z : L` belongs to `epicenter k L` iff it is central and annihilated by every
alternating `2`-cocycle. -/
theorem mem_epicenter_iff_forall_twoCocycle {z : L} :
    z ∈ epicenter k L ↔
      z ∈ center k L ∧
        ∀ α : LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k), ∀ y : L,
          α.1 z y = 0 :=
  mem_epicenter_iff k L

private lemma center_image_of_central_ext {E : Type*} [LieRing E] [LieAlgebra k E]
    (q : E →ₗ⁅k⁆ L) (hq : q.IsCentralExtension) (z : L) :
    z ∈ (center k E).map q ↔
      z ∈ center k L ∧ ∀ s : L →ₗ[k] E, (∀ x, q (s x) = x) → ∀ y : L,
        ⁅s z, s y⁆ - s ⁅z, y⁆ = 0 := by
  constructor
  · intro hzmap
    obtain ⟨⟨e, he⟩, rfl⟩ := LieIdeal.mem_map_of_surjective hq.surjective hzmap
    refine ⟨?_, ?_⟩
    · rw [LieModule.mem_maxTrivSubmodule]
      intro y
      obtain ⟨e', rfl⟩ := hq.surjective y
      rw [← LieHom.map_lie, (LieModule.mem_maxTrivSubmodule k E E _).mp he e', map_zero]
    · intro s hs y
      have hdiff : s (q e) - e ∈ q.ker := by
        rw [LieHom.mem_ker, map_sub, hs (q e), sub_self]
      have hcent : s (q e) - e ∈ center k E := hq.ker_le_center hdiff
      have he_eq : s (q e) = e + (s (q e) - e) := by abel
      have h1 : ⁅s (q e), s y⁆ = 0 := by
        rw [he_eq, add_lie, ← lie_skew e (s y),
          (LieModule.mem_maxTrivSubmodule k E E _).mp he (s y), neg_zero, zero_add,
          ← lie_skew _ (s y), (LieModule.mem_maxTrivSubmodule k E E _).mp hcent (s y), neg_zero]
      have hq0 : ⁅q e, y⁆ = 0 := by
        obtain ⟨e', rfl⟩ := hq.surjective y
        rw [← LieHom.map_lie, ← lie_skew e e',
          (LieModule.mem_maxTrivSubmodule k E E _).mp he e', neg_zero, map_zero]
      rw [h1, hq0, map_zero, sub_zero]
  · rintro ⟨hz, hcoc⟩
    obtain ⟨s, hs⟩ : ∃ s : L →ₗ[k] E, q.toLinearMap.comp s = LinearMap.id :=
      (q.toLinearMap).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr hq.surjective)
    have hs' : ∀ x, q (s x) = x := fun x ↦ LinearMap.congr_fun hs x
    have hcoc_z := hcoc s hs'
    have hz0 : ∀ y : L, ⁅z, y⁆ = 0 := fun y ↦ by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L _).mp hz y, neg_zero]
    rw [← hs' z]
    refine LieIdeal.mem_map ?_
    rw [LieModule.mem_maxTrivSubmodule]
    intro e
    have hdiff : e - s (q e) ∈ q.ker := by
      rw [LieHom.mem_ker, map_sub, hs' (q e), sub_self]
    have hcent : e - s (q e) ∈ center k E := hq.ker_le_center hdiff
    have he_eq : e = s (q e) + (e - s (q e)) := by abel
    rw [he_eq, add_lie, ← lie_skew (e - s (q e)) (s z),
      (LieModule.mem_maxTrivSubmodule k E E _).mp hcent (s z), neg_zero, add_zero]
    have hbr := hcoc_z (q e)
    rw [hz0 (q e), map_zero, sub_zero] at hbr
    rw [← lie_skew, hbr, neg_zero]

/-- For every central extension `q : E →ₗ⁅k⁆ L`, `epicenter k L ≤ (center k E).map q`. -/
theorem epicenter_le_map_center_of_isCentralExtension {E : Type*} [LieRing E] [LieAlgebra k E]
    (q : E →ₗ⁅k⁆ L) (hq : q.IsCentralExtension) :
    epicenter k L ≤ (center k E).map q := by
  intro z hz
  rw [center_image_of_central_ext k L q hq]
  refine ⟨hz.1, fun s hs y ↦ ?_⟩
  have hz0 : ⁅z, y⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L _).mp hz.1 y, neg_zero]
  rw [hz0, map_zero, sub_zero]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ ↦ ?_
  let αAlt : L [⋀^Fin 2]→ₗ[k] TrivialLieModule k L k :=
    { toFun := fun v ↦
        (TrivialLieModule.equiv k L k).symm (φ (⁅s (v 0), s (v 1)⁆ - s ⁅v 0, v 1⁆))
      map_update_add' := fun v i a b ↦ by
        apply (TrivialLieModule.equiv k L k).injective
        rw [map_add]
        fin_cases i <;> simp [map_add, add_lie, lie_add] <;> ring
      map_update_smul' := fun v i r a ↦ by
        apply (TrivialLieModule.equiv k L k).injective
        rw [map_smul]
        fin_cases i <;> simp [map_smul, smul_lie, lie_smul] <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        apply (TrivialLieModule.equiv k L k).injective
        rw [map_zero]
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | (dsimp at hv; rw [hv, lie_self, lie_self, map_zero, sub_zero, map_zero,
              LinearEquiv.apply_symm_apply]) }
  have hαAlt : ∀ u v : L,
      αAlt ![u, v] = (TrivialLieModule.equiv k L k).symm (φ (⁅s u, s v⁆ - s ⁅u, v⁆)) :=
    fun _ _ ↦ rfl
  let α : LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k) :=
    ⟨TauCeti.LieModule.Cohomology.twoCochainEquiv k L (TrivialLieModule k L k) αAlt, by
      rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]
      intro a b c
      apply (TrivialLieModule.equiv k L k).injective
      rw [map_add, TauCeti.LieModule.Cohomology.twoCochainEquiv_apply,
        TauCeti.LieModule.Cohomology.twoCochainEquiv_apply,
        TauCeti.LieModule.Cohomology.twoCochainEquiv_apply,
        hαAlt, hαAlt, hαAlt, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      have hc_mem : ∀ u v : L, ⁅s u, s v⁆ - s ⁅u, v⁆ ∈ q.ker := fun u v ↦ by
        rw [LieHom.mem_ker, map_sub, LieHom.map_lie, hs u, hs v, hs ⁅u, v⁆, sub_self]
      have hc_cent : ∀ u v : L, ⁅s u, s v⁆ - s ⁅u, v⁆ ∈ center k E := fun u v ↦
        hq.ker_le_center (hc_mem u v)
      have hl : ∀ u v w : L, ⁅s u, ⁅s v, s w⁆ - s ⁅v, w⁆⁆ = 0 := fun u v w ↦
        (LieModule.mem_maxTrivSubmodule k E E _).mp (hc_cent v w) (s u)
      have hs_ab := hl c a b
      have hs_bc := hl a b c
      have hs_ca := hl b c a
      have h1 : ⁅s a, s ⁅b, c⁆⁆ = ⁅s a, ⁅s b, s c⁆⁆ := by
        have h := hs_bc
        rw [lie_sub, sub_eq_zero] at h
        exact h.symm
      have h2 : ⁅s b, s ⁅c, a⁆⁆ = ⁅s b, ⁅s c, s a⁆⁆ := by
        have h := hs_ca
        rw [lie_sub, sub_eq_zero] at h
        exact h.symm
      have h3 : ⁅s c, s ⁅a, b⁆⁆ = ⁅s c, ⁅s a, s b⁆⁆ := by
        have h := hs_ab
        rw [lie_sub, sub_eq_zero] at h
        exact h.symm
      have hjacL : ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ = 0 := lie_jacobi a b c
      have hzero : (⁅s a, s ⁅b, c⁆⁆ - s ⁅a, ⁅b, c⁆⁆) + (⁅s b, s ⁅c, a⁆⁆ - s ⁅b, ⁅c, a⁆⁆) +
          (⁅s c, s ⁅a, b⁆⁆ - s ⁅c, ⁅a, b⁆⁆) = 0 := by
        rw [h1, h2, h3]
        have hs0 : s ⁅a, ⁅b, c⁆⁆ + s ⁅b, ⁅c, a⁆⁆ + s ⁅c, ⁅a, b⁆⁆ = 0 := by
          rw [← map_add, ← map_add, hjacL, map_zero]
        have he0 : ⁅s a, ⁅s b, s c⁆⁆ + ⁅s b, ⁅s c, s a⁆⁆ + ⁅s c, ⁅s a, s b⁆⁆ = 0 :=
          lie_jacobi (s a) (s b) (s c)
        calc (⁅s a, ⁅s b, s c⁆⁆ - s ⁅a, ⁅b, c⁆⁆) + (⁅s b, ⁅s c, s a⁆⁆ - s ⁅b, ⁅c, a⁆⁆) +
              (⁅s c, ⁅s a, s b⁆⁆ - s ⁅c, ⁅a, b⁆⁆)
            = (⁅s a, ⁅s b, s c⁆⁆ + ⁅s b, ⁅s c, s a⁆⁆ + ⁅s c, ⁅s a, s b⁆⁆) -
                (s ⁅a, ⁅b, c⁆⁆ + s ⁅b, ⁅c, a⁆⁆ + s ⁅c, ⁅a, b⁆⁆) := by abel
          _ = 0 - 0 := by rw [he0, hs0]
          _ = 0 := sub_zero 0
      have h1' : ⁅s ⁅a, b⁆, s c⁆ - s ⁅⁅a, b⁆, c⁆ = -(⁅s c, s ⁅a, b⁆⁆ - s ⁅c, ⁅a, b⁆⁆) := by
        rw [← lie_skew (s ⁅a, b⁆) (s c), ← lie_skew ⁅a, b⁆ c, map_neg]
        abel
      have h2' : ⁅s b, s ⁅a, c⁆⁆ - s ⁅b, ⁅a, c⁆⁆ = -(⁅s b, s ⁅c, a⁆⁆ - s ⁅b, ⁅c, a⁆⁆) := by
        conv_lhs => rw [← lie_skew a c]; simp only [map_neg, lie_neg]
        abel
      have hgoal : ⁅s a, s ⁅b, c⁆⁆ - s ⁅a, ⁅b, c⁆⁆ -
          ((⁅s ⁅a, b⁆, s c⁆ - s ⁅⁅a, b⁆, c⁆) + (⁅s b, s ⁅a, c⁆⁆ - s ⁅b, ⁅a, c⁆⁆)) =
          (⁅s a, s ⁅b, c⁆⁆ - s ⁅a, ⁅b, c⁆⁆) + (⁅s b, s ⁅c, a⁆⁆ - s ⁅b, ⁅c, a⁆⁆) +
            (⁅s c, s ⁅a, b⁆⁆ - s ⁅c, ⁅a, b⁆⁆) := by
        rw [h1', h2']
        abel
      rw [← sub_eq_zero, ← map_add, ← map_sub, hgoal, hzero, map_zero]⟩
  have hzero := congrArg (TrivialLieModule.equiv k L k) (hz.2 α y)
  change TrivialLieModule.equiv k L k
    (TauCeti.LieModule.Cohomology.twoCochainEquiv k L (TrivialLieModule k L k) αAlt z y) = 0
    at hzero
  rw [TauCeti.LieModule.Cohomology.twoCochainEquiv_apply, hαAlt,
    LinearEquiv.apply_symm_apply, hz0, map_zero, sub_zero] at hzero
  exact hzero

/-- When `K ≤ center k L` is a central ideal such that `L ⧸ K` is capable, we have
`epicenter k L ≤ K`. -/
theorem epicenter_le_of_isCapable_quotient (K : LieIdeal k L) (_hK : K ≤ center k L)
    (hcap : IsCapable k (L ⧸ K)) :
    epicenter k L ≤ K := by
  obtain ⟨E, _, _, _, ⟨e⟩⟩ := hcap
  let q₀ : E →ₗ⁅k⁆ (L ⧸ K) := e.symm.toLieHom.comp (center k E).mkQ
  have hq₀ : Function.Surjective q₀ := e.symm.surjective.comp (center k E).surjective_mkQ
  have hker_q₀ : q₀.ker = center k E := by
    ext u
    rw [LieHom.mem_ker, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      map_eq_zero_iff e.symm e.symm.injective, LieIdeal.mkQ_eq_zero]
  let P : LieSubalgebra k (L × E) :=
    { carrier := {p : L × E | K.mkQ p.1 = q₀ p.2}
      add_mem' := fun {a b} ha hb ↦ by
        change K.mkQ (a.1 + b.1) = q₀ (a.2 + b.2)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by change K.mkQ 0 = q₀ 0; simp
      smul_mem' := fun r {a} ha ↦ by
        change K.mkQ (r • a.1) = q₀ (r • a.2)
        rw [map_smul, map_smul, ha]
      lie_mem' := fun {a b} ha hb ↦ by
        change K.mkQ ⁅a.1, b.1⁆ = q₀ ⁅a.2, b.2⁆
        rw [LieHom.map_lie, LieHom.map_lie, ha, hb] }
  let p₁ : P →ₗ⁅k⁆ L := (LieHom.fst k L E).comp P.incl
  have hp₁_surj : Function.Surjective p₁ := by
    intro x
    obtain ⟨u, hu⟩ := hq₀ (K.mkQ x)
    exact ⟨⟨(x, u), hu.symm⟩, rfl⟩
  have hp₁_cent : p₁.IsCentralExtension := by
    refine ⟨hp₁_surj, fun ⟨⟨x, u⟩, hxu⟩ hx ↦ ?_⟩
    have hx0 : x = 0 := hx
    subst hx0
    have hu_ker : u ∈ q₀.ker := by
      rw [LieHom.mem_ker, ← hxu, map_zero]
    rw [hker_q₀] at hu_ker
    rw [LieModule.mem_maxTrivSubmodule]
    rintro ⟨⟨y, v⟩, _⟩
    apply Subtype.ext
    ext <;> simp [(LieModule.mem_maxTrivSubmodule k E E _).mp hu_ker v]
  have hle := epicenter_le_map_center_of_isCentralExtension k L p₁ hp₁_cent
  intro z hz
  obtain ⟨⟨⟨⟨x, u⟩, hxu⟩, hcent⟩, hxz⟩ := LieIdeal.mem_map_of_surjective hp₁_surj (hle hz)
  have hu_cent : u ∈ center k E := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro v
    obtain ⟨y, hy⟩ := K.surjective_mkQ (q₀ v)
    have hq : (y, v) ∈ P := hy
    exact congrArg (fun p : P ↦ p.1.2)
      ((LieModule.mem_maxTrivSubmodule k P P _).mp hcent ⟨(y, v), hq⟩)
  have hu0 : q₀ u = 0 := by rw [← LieHom.mem_ker, hker_q₀]; exact hu_cent
  have hx_eq : x = z := hxz
  have hzK : K.mkQ z = 0 := hx_eq ▸ (hxu.trans hu0)
  exact K.mkQ_eq_zero.mp hzK

section FiniteDimEpicenter

private lemma mem_epicenter_of_forall_mem_twoCocycle
    {V : Submodule k (LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k))}
    (hV : IsCompl V (LieModule.Cohomology.twoCoboundary k L (TrivialLieModule k L k)))
    {z : L} (hz : z ∈ center k L)
    (hVan : ∀ α ∈ V, ∀ y : L, α.1 z y = 0) :
    z ∈ epicenter k L := by
  refine ⟨hz, fun α y ↦ ?_⟩
  obtain ⟨v, hv, b, hb, hvb⟩ := Submodule.mem_sup.mp
    (hV.codisjoint.eq_top ▸ Submodule.mem_top (x := α))
  rw [← hvb]
  have hsum : ((v + b : LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :
      LieModule.Cohomology.twoCochain k L (TrivialLieModule k L k)) z y =
      v.1 z y + b.1 z y := by
    rw [Submodule.coe_add, LieModule.Cohomology.add_apply_apply]
  change ((v + b : LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :
    LieModule.Cohomology.twoCochain k L (TrivialLieModule k L k)) z y = 0
  rw [hsum]
  have hv0 : v.1 z y = 0 := hVan v hv y
  obtain ⟨f, hf⟩ := LieModule.Cohomology.mem_twoCoboundary_iff.mp hb
  have hb0 : b.1 z y = 0 := by
    have hz0 : ⁅z, y⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L _).mp hz y, neg_zero]
    rw [← hf, LieModule.Cohomology.coe_d₁₂Cocycle,
      LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, hz0, map_zero, neg_zero]
  rw [hv0, hb0, add_zero]

private noncomputable def evalTupleTwoCocycleBilin {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :
    L →ₗ[k] L →ₗ[k] (Fin d → k) where
  toFun x :=
    { toFun := fun y i ↦ TrivialLieModule.equiv k L k ((f i).1 x y)
      map_add' := fun y₁ y₂ ↦ funext fun i ↦ by
        rw [map_add, map_add, Pi.add_apply]
      map_smul' := fun r y ↦ funext fun i ↦ by
        rw [map_smul, map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ funext fun i ↦ by
    change TrivialLieModule.equiv k L k ((f i).1 (x₁ + x₂) y) =
      TrivialLieModule.equiv k L k ((f i).1 x₁ y) +
        TrivialLieModule.equiv k L k ((f i).1 x₂ y)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' r x := LinearMap.ext fun y ↦ funext fun i ↦ by
    change TrivialLieModule.equiv k L k ((f i).1 (r • x) y) =
      r • TrivialLieModule.equiv k L k ((f i).1 x y)
    rw [map_smul, LinearMap.smul_apply, map_smul]

private lemma evalTupleTwoCocycleBilin_apply {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k))
    (x y : L) (i : Fin d) :
    evalTupleTwoCocycleBilin k L f x y i = TrivialLieModule.equiv k L k ((f i).1 x y) :=
  rfl

private noncomputable def evalTupleTwoCocycleLinear {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :
    L →ₗ[k] L →ₗ[k] TrivialLieModule k L (Fin d → k) :=
  (evalTupleTwoCocycleBilin k L f).compr₂ (TrivialLieModule.equiv k L (Fin d → k)).symm.toLinearMap

private lemma evalTupleTwoCocycleLinear_apply {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) (x y : L) :
    evalTupleTwoCocycleLinear k L f x y =
      (TrivialLieModule.equiv k L (Fin d → k)).symm (evalTupleTwoCocycleBilin k L f x y) :=
  rfl

private noncomputable def evalTupleTwoCocycleCochain {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :
    LieModule.Cohomology.twoCochain k L (TrivialLieModule k L (Fin d → k)) :=
  ⟨evalTupleTwoCocycleLinear k L f, fun x ↦ by
    rw [evalTupleTwoCocycleLinear_apply]
    refine (TrivialLieModule.equiv k L (Fin d → k)).injective ?_
    rw [LinearEquiv.apply_symm_apply, map_zero]
    funext i
    rw [evalTupleTwoCocycleBilin_apply, LieModule.Cohomology.twoCochain_alt (f i).1 x,
      map_zero, Pi.zero_apply]⟩

private lemma evalTupleTwoCocycleCochain_apply {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) (x y : L) :
    evalTupleTwoCocycleCochain k L f x y =
      (TrivialLieModule.equiv k L (Fin d → k)).symm (evalTupleTwoCocycleBilin k L f x y) :=
  rfl

private lemma evalTupleTwoCocycle_mem {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :
    evalTupleTwoCocycleCochain k L f ∈
      LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L (Fin d → k)) := by
  rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]
  intro a b c
  rw [evalTupleTwoCocycleCochain_apply, evalTupleTwoCocycleCochain_apply,
    evalTupleTwoCocycleCochain_apply]
  refine (TrivialLieModule.equiv k L (Fin d → k)).injective ?_
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  funext i
  rw [Pi.add_apply, evalTupleTwoCocycleBilin_apply, evalTupleTwoCocycleBilin_apply,
    evalTupleTwoCocycleBilin_apply, ← map_add]
  exact congrArg (TrivialLieModule.equiv k L k)
    ((LieModule.Cohomology.mem_twoCocycle_iff_of_trivial k L (TrivialLieModule k L k)
      (f i).1).mp (f i).2 a b c)

private noncomputable def evalTupleTwoCocycle {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :
    LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L (Fin d → k)) :=
  ⟨evalTupleTwoCocycleCochain k L f, evalTupleTwoCocycle_mem k L f⟩

private lemma evalTupleTwoCocycle_apply {d : ℕ}
    (f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) (x y : L) :
    (evalTupleTwoCocycle k L f :
      LieModule.Cohomology.twoCochain k L (TrivialLieModule k L (Fin d → k))) x y =
      (TrivialLieModule.equiv k L (Fin d → k)).symm (evalTupleTwoCocycleBilin k L f x y) :=
  rfl

private noncomputable def lieIdealQuotEquivOfEq {G : Type*} [LieRing G] [LieAlgebra k G]
    {I J : LieIdeal k G} (h : I = J) :
    (G ⧸ I) ≃ₗ⁅k⁆ (G ⧸ J) := by
  subst h
  exact LieEquiv.refl

private noncomputable def quotBotLieEquiv : (L ⧸ (⊥ : LieIdeal k L)) ≃ₗ⁅k⁆ L :=
  have hbot : (⊥ : LieIdeal k L) = (LieHom.id : L →ₗ⁅k⁆ L).ker := by
    ext x
    simp
  (lieIdealQuotEquivOfEq k hbot).trans
    (LieHom.quotKerEquivOfSurjective LieHom.id Function.surjective_id)

private lemma quotient_center_equiv_of_lieEquiv {E₁ E₂ : Type*} [LieRing E₁] [LieAlgebra k E₁]
    [LieRing E₂] [LieAlgebra k E₂] (e : E₁ ≃ₗ⁅k⁆ E₂) :
    Nonempty ((E₁ ⧸ center k E₁) ≃ₗ⁅k⁆ (E₂ ⧸ center k E₂)) := by
  have he1 : center k E₁ ≤ ((center k E₂).mkQ.comp e.toLieHom).ker := by
    intro x hx
    rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero, LieEquiv.coe_toLieHom,
      LieModule.mem_maxTrivSubmodule]
    intro y
    obtain ⟨u, rfl⟩ := e.surjective y
    change ⁅e u, e x⁆ = 0
    rw [← LieEquiv.map_lie, (LieModule.mem_maxTrivSubmodule k E₁ E₁ _).mp hx u, map_zero]
  have he2 : center k E₂ ≤ ((center k E₁).mkQ.comp e.symm.toLieHom).ker := by
    intro y hy
    rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero, LieEquiv.coe_toLieHom,
      LieModule.mem_maxTrivSubmodule]
    intro x
    obtain ⟨v, rfl⟩ := e.symm.surjective x
    change ⁅e.symm v, e.symm y⁆ = 0
    rw [← LieEquiv.map_lie, (LieModule.mem_maxTrivSubmodule k E₂ E₂ _).mp hy v, map_zero]
  let f : (E₁ ⧸ center k E₁) →ₗ⁅k⁆ (E₂ ⧸ center k E₂) :=
    (center k E₁).liftQ ((center k E₂).mkQ.comp e.toLieHom) he1
  let g : (E₂ ⧸ center k E₂) →ₗ⁅k⁆ (E₁ ⧸ center k E₁) :=
    (center k E₂).liftQ ((center k E₁).mkQ.comp e.symm.toLieHom) he2
  refine ⟨{ f with
    invFun := g
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := (center k E₁).surjective_mkQ q
      change g (f ((center k E₁).mkQ x)) = (center k E₁).mkQ x
      simp [f, g]
    right_inv := fun q ↦ by
      obtain ⟨y, rfl⟩ := (center k E₂).surjective_mkQ q
      change f (g ((center k E₂).mkQ y)) = (center k E₂).mkQ y
      simp [f, g] }⟩

variable [FiniteDimensional k L]

private lemma finite_twoCocycle_submodule
    (V : Submodule k (LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k))) :
    Module.Finite k ↥V := by
  have _ : Module.Finite k (TrivialLieModule k L k) :=
    Module.Finite.equiv (TrivialLieModule.equiv k L k).symm
  have _ : Module.Finite k (L →ₗ[k] L →ₗ[k] TrivialLieModule k L k) := inferInstance
  have _ : Module.Finite k ↥(LieModule.Cohomology.twoCochain k L (TrivialLieModule k L k)) :=
    inferInstance
  have _ : Module.Finite k ↥(LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)) :=
    inferInstance
  exact inferInstance

private lemma isCapable_quotient_epicenter_of_basis
    (V : Submodule k (LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k)))
    (hV : IsCompl (LieModule.Cohomology.twoCoboundary k L (TrivialLieModule k L k)) V)
    {d : ℕ} (b : Module.Basis (Fin d) k V) [Small.{uL} k] :
    IsCapable k (L ⧸ epicenter k L) := by
  let f : Fin d → LieModule.Cohomology.twoCocycle k L (TrivialLieModule k L k) := fun i ↦ (b i).1
  let ω := evalTupleTwoCocycle k L f
  let E := LieAlgebra.ofTwoCocycle ω
  have _ : Module.Finite k (TrivialLieModule k L (Fin d → k)) :=
    Module.Finite.equiv (TrivialLieModule.equiv k L (Fin d → k)).symm
  have hfin_E : FiniteDimensional k E := Module.Finite.equiv (ofProdLinearEquiv ω)
  let p : E →ₗ⁅k⁆ L := ofTwoCocycle.proj ω
  have hp_cent : p.IsCentralExtension := LieHom.isCentralExtension_ofTwoCocycle_proj ω
  have hp_surj : Function.Surjective p := hp_cent.surjective
  have hker_cent : (center k E).map p = epicenter k L := by
    apply le_antisymm
    · intro z hzmap
      obtain ⟨⟨e, he⟩, rfl⟩ := LieIdeal.mem_map_of_surjective hp_surj hzmap
      have hz : p e ∈ center k L := by
        rw [LieModule.mem_maxTrivSubmodule]
        intro y
        obtain ⟨e', rfl⟩ := hp_surj y
        rw [← LieHom.map_lie, (LieModule.mem_maxTrivSubmodule k E E _).mp he e', map_zero]
      refine mem_epicenter_of_forall_mem_twoCocycle k L hV.symm hz fun α hα y ↦ ?_
      have he' : e = ofProd ω (p e, ((ofProd ω).symm e).2) := by
        have hp : (ofProd ω).symm e = (p e, ((ofProd ω).symm e).2) :=
          Prod.ext (ofTwoCocycle.proj_apply ω e).symm rfl
        exact ((ofProd ω).apply_symm_apply e).symm.trans (congrArg (ofProd ω) hp)
      have hbr : ⁅e, ofProd ω (y, 0)⁆ = 0 := by
        rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k E E _).mp he (ofProd ω (y, 0)), neg_zero]
      rw [he', bracket_ofTwoCocycle] at hbr
      have hsnd := congrArg Prod.snd ((ofProd ω).injective hbr)
      simp only [Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero] at hsnd
      have hsnd' : (ω : LieModule.Cohomology.twoCochain k L (TrivialLieModule k L (Fin d → k)))
          (p e) y = 0 := hsnd
      rw [evalTupleTwoCocycle_apply] at hsnd'
      have hsnd'' := congrArg (TrivialLieModule.equiv k L (Fin d → k)) hsnd'
      rw [LinearEquiv.apply_symm_apply, map_zero] at hsnd''
      have hcoord : ∀ i : Fin d, (f i).1.1 (p e) y = 0 := fun i ↦ by
        have hi := congrFun hsnd'' i
        rw [evalTupleTwoCocycleBilin_apply, Pi.zero_apply] at hi
        exact (TrivialLieModule.equiv k L k).injective (hi.trans (map_zero _).symm)
      have hsum : (⟨α, hα⟩ : V) = ∑ i : Fin d, b.repr ⟨α, hα⟩ i • b i :=
        (b.sum_repr ⟨α, hα⟩).symm
      have hα_eq : α = ∑ i : Fin d, b.repr ⟨α, hα⟩ i • f i := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hsum
      have hα1 : (α : LieModule.Cohomology.twoCochain k L (TrivialLieModule k L k)) =
          ∑ i : Fin d, b.repr ⟨α, hα⟩ i •
            ((f i : LieModule.Cohomology.twoCochain k L (TrivialLieModule k L k))) := by
        have h := congrArg Subtype.val hα_eq
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
      have hα2 : (α.1 : L →ₗ[k] L →ₗ[k] TrivialLieModule k L k) =
          ∑ i : Fin d, b.repr ⟨α, hα⟩ i •
            ((f i).1.1 : L →ₗ[k] L →ₗ[k] TrivialLieModule k L k) := by
        have h := congrArg Subtype.val hα1
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
      change (α.1.1 (p e)) y = 0
      rw [hα2, LinearMap.sum_apply, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hcoord i, smul_zero]
    · exact epicenter_le_map_center_of_isCentralExtension k L p hp_cent
  have hle_ker : p.ker ≤ center k E := hp_cent.ker_le_center
  let pBar : E →ₗ⁅k⁆ (L ⧸ epicenter k L) := (epicenter k L).mkQ.comp p
  have hpBar_surj : Function.Surjective pBar := (epicenter k L).surjective_mkQ.comp hp_surj
  have hpBar_ker : pBar.ker = center k E := by
    ext e
    rw [LieHom.mem_ker, LieHom.comp_apply, LieIdeal.mkQ_eq_zero, ← hker_cent]
    constructor
    · intro hemap
      obtain ⟨⟨e', he'⟩, hee'⟩ := LieIdeal.mem_map_of_surjective hp_surj hemap
      have hdiff : e - e' ∈ p.ker := by
        rw [LieHom.mem_ker, map_sub, hee', sub_self]
      simpa [sub_add_cancel] using add_mem (hle_ker hdiff) he'
    · intro he
      exact LieIdeal.mem_map he
  let iso := pBar.quotKerEquivOfSurjective hpBar_surj
  let eEquiv : (L ⧸ epicenter k L) ≃ₗ⁅k⁆ (E ⧸ center k E) :=
    (iso.symm).trans (lieIdealQuotEquivOfEq k hpBar_ker)
  have _ : Small.{uL} L := small_self L
  have _ : Small.{uL} (Fin d → k) := inferInstance
  have _ : Small.{uL} (TrivialLieModule k L (Fin d → k)) :=
    small_map (TrivialLieModule.equiv k L (Fin d → k)).toEquiv
  have _ : Small.{uL} E := small_map (ofProdLinearEquiv ω).symm.toEquiv
  let S : Type uL := Shrink.{uL} E
  let e₀ : S ≃ E := (equivShrink E).symm
  let _ : AddCommGroup S := e₀.addCommGroup
  let eAdd : S ≃+ E := e₀.addEquiv
  let _ : Module k S := eAdd.module k
  let eLin : S ≃ₗ[k] E := eAdd.linearEquiv k
  let _ : LieRing S := eLin.toAddEquiv.lieRing
  let _ : LieAlgebra k S := eLin.lieAlgebra
  let eLie : S ≃ₗ⁅k⁆ E := eLin.lieEquiv k
  have hfin_S : FiniteDimensional k S := Module.Finite.equiv eLin.symm
  obtain ⟨eQuot⟩ := quotient_center_equiv_of_lieEquiv k eLie
  exact ⟨S, inferInstance, inferInstance, hfin_S, ⟨eEquiv.trans eQuot.symm⟩⟩

/-- For any finite-dimensional Lie algebra `L` over `k`, `L ⧸ epicenter k L` is capable. -/
theorem isCapable_quotient_epicenter : IsCapable k (L ⧸ epicenter k L) := by
  by_cases hsub : Subsingleton L
  · let _ : Subsingleton L := hsub
    have _ : Subsingleton (L ⧸ epicenter k L) :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := (epicenter k L).surjective_mkQ a
        obtain ⟨y, rfl⟩ := (epicenter k L).surjective_mkQ b
        rw [Subsingleton.elim x y]⟩
    have _ : Subsingleton (L ⧸ center k L) :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := (center k L).surjective_mkQ a
        obtain ⟨y, rfl⟩ := (center k L).surjective_mkQ b
        rw [Subsingleton.elim x y]⟩
    exact ⟨L, inferInstance, inferInstance, inferInstance, ⟨{
      toFun := 0
      invFun := 0
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      map_lie' := fun {_ _} ↦ Subsingleton.elim _ _
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩⟩
  · have _ : Nontrivial L := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : L)
    have _ : Small.{uL} L := small_self L
    have _ : Small.{uL} k := small_of_injective (smul_left_injective k hx₀)
    obtain ⟨V, hV⟩ :=
      Submodule.exists_isCompl (LieModule.Cohomology.twoCoboundary k L (TrivialLieModule k L k))
    have _ : Module.Finite k ↥V := finite_twoCocycle_submodule k L V
    exact isCapable_quotient_epicenter_of_basis k L V hV (Module.finBasis k V)

/-- `L` is capable if and only if `epicenter k L = ⊥`. -/
theorem isCapable_iff_epicenter_eq_bot : IsCapable k L ↔ epicenter k L = ⊥ := by
  constructor
  · intro h
    have hbot : IsCapable k (L ⧸ (⊥ : LieIdeal k L)) := by
      obtain ⟨E, h1, h2, h3, ⟨e⟩⟩ := h
      exact ⟨E, h1, h2, h3, ⟨(quotBotLieEquiv k L).trans e⟩⟩
    exact le_antisymm (epicenter_le_of_isCapable_quotient k L ⊥ bot_le hbot) bot_le
  · intro h
    have hcap := isCapable_quotient_epicenter k L
    rw [h] at hcap
    obtain ⟨E, h1, h2, h3, ⟨e⟩⟩ := hcap
    exact ⟨E, h1, h2, h3, ⟨(quotBotLieEquiv k L).symm.trans e⟩⟩

end FiniteDimEpicenter

end CapabilityAndEpicenter

end LieAlgebra
