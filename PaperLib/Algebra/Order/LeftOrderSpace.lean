/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.Algebra.Order.DynamicalOrderIso
import Mathlib.Data.Finset.Max
import Mathlib.Order.Quotient
import Mathlib.Tactic.Group
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# The Compact Polish Space of Left-Orderings, Conjugacy Dynamics, and Convex Subgroups

This module develops the compact zero-dimensional space `Group.LeftPositiveCone G`
($\mathrm{LO}(G)$) of left-invariant linear orders on a group `G`, its conjugacy $G$-action and
countable Borel orbit equivalence relation $E_{\mathsf{lo}}(G)$, its free part $\mathrm{LO}((G))$,
and convex and left-relatively convex subgroups with lexicographic cone replacement, all proved
under standard Lean axioms:

1. **Three-way characterization of left-orderability** (`Group.isLeftOrderable_tfae`):
   equivalence of `Group.IsLeftOrderable G`, existence of a left positive cone, and existence of an
   injective homomorphism `G →* (Ω ≃o Ω)` for a linearly ordered set `Ω` in the same universe.
2. **Compact Polish $G$-space structure on `Group.LeftPositiveCone G`**:
   the indicator map `toBoolFun : LeftPositiveCone G → (G → Bool)` has closed range
   (`isClosed_range_toBoolFun`), inducing a compact, Hausdorff, totally disconnected topology that
   is second-countable, Polish, and standard Borel whenever `Countable G`. Subbasic clopen sets
   `basicOpen g = {P | g ∈ P}` generate the topology via finite intersections
   (`isTopologicalBasis_finset_inter_basicOpen`, `mem_nhds_iff_exists_finset_basicOpen`).
3. **Conjugacy action, $E_{\mathsf{lo}}(G)$, order reversal, and the free part $\mathrm{LO}((G))$**:
   conjugation `g • P = {x | g⁻¹ * x * g ∈ P}` defines a continuous action whose orbit equivalence
   relation `conjSetoid G` is countable Borel for countable `G` (`isCountableBorel_conjSetoid`).
   Order reversal `opposite` gives an equivariant involutive homeomorphism `oppositeHomeomorph`,
   group isomorphisms induce equivariant homeomorphisms `ofMulEquiv`, and every point
   `P ∈ freePart G` on a nontrivial group is a condensation point of its conjugacy orbit
   (`clusterPt_orbit_of_mem_freePart`).
4. **Convex and left-relatively convex subgroups & lexicographic cone replacement**:
   `Subgroup.IsConvexFor` and `Subgroup.IsRelativelyConvex` are characterized via
   `Set.OrdConnected`, positive intervals, and left-invariant linear orders on `G ⧸ C`
   (`Subgroup.isRelativelyConvex_iff_exists_smulMono_quotient`). Conjugation by a convex subgroup
   preserves positivity outside it (`Subgroup.IsConvexFor.conj_mem_of_notMem`), enabling continuous,
   injective, $C$-equivariant lexicographic cone replacement `LeftPositiveCone.replaceConvex` and
   condensation transfer (`clusterPt_orbit_of_isConvexFor`). Concrete classifications on
   `Multiplicative ℤ` establish cardinality `2`, isolation, and convex-subgroup simplicity.

## Main definitions

- `Group.LeftPositiveCone.toBoolFun`, `Group.LeftPositiveCone.basicOpen`,
  `Group.LeftPositiveCone.conjAct`, `Group.LeftPositiveCone.conjSetoid`,
  `Group.LeftPositiveCone.opposite`, `Group.LeftPositiveCone.oppositeHomeomorph`,
  `Group.LeftPositiveCone.freePart`, `Group.LeftPositiveCone.restrict`,
  `Group.LeftPositiveCone.ofMulEquiv`.
- `Subgroup.IsConvexFor`, `Subgroup.IsRelativelyConvex`, `Group.LeftPositiveCone.replaceConvex`.
- `Group.LeftPositiveCone.intPos`, `Group.LeftPositiveCone.intNeg`.

## Main results

- `Group.isLeftOrderable_tfae`.
- `Group.LeftPositiveCone.isClosed_range_toBoolFun`,
  `Group.LeftPositiveCone.isClosedEmbedding_toBoolFun`,
  `Group.LeftPositiveCone.isTopologicalBasis_finset_inter_basicOpen`,
  `Group.LeftPositiveCone.mem_nhds_iff_exists_finset_basicOpen`.
- `Group.LeftPositiveCone.isCountableBorel_conjSetoid`,
  `Group.LeftPositiveCone.infinite_orbit_of_mem_freePart`,
  `Group.LeftPositiveCone.clusterPt_orbit_of_mem_freePart`.
- `Subgroup.IsConvexFor.conj_mem_of_notMem`,
  `Subgroup.isRelativelyConvex_iff_exists_smulMono_quotient`,
  `Group.LeftPositiveCone.replaceConvex_smul_eq`,
  `Group.LeftPositiveCone.clusterPt_orbit_of_isConvexFor`.
- `Group.LeftPositiveCone.card_multiplicative_int`,
  `Group.LeftPositiveCone.isOpen_singleton_multiplicative_int`,
  `Subgroup.isConvexFor_multiplicative_int_iff`.

## References

- A. S. Sikora, *Topology on the spaces of orderings of groups*, Bull. London Math. Soc. **36**
  (2004), 519–526, `doi:10.1112/s0024609303003060`.
- D. Witte Morris, *Amenable groups that act on the line*, Algebr. Geom. Topol. **6** (2006),
  2509–2518, `doi:10.2140/agt.2006.6.2509`.
- A. Navas, *On the dynamics of (left) orderable groups*, Ann. Inst. Fourier **60** (2010),
  1685–1740, `doi:10.5802/aif.2570`.
- A. Navas, *Groups of Circle Diffeomorphisms*, Chicago Lectures in Math., Univ. of Chicago Press,
  2011, `doi:10.7208/chicago/9780226569505.001.0001`.
- A. Clay and D. Rolfsen, *Ordered Groups and Topology*, Grad. Stud. Math. **176**, AMS, 2016,
  `doi:10.1090/gsm/176`.

## Tags

left-orderable group, space of left-orderings, Polish space, convex subgroup
-/

public section

open Filter Set Topology

universe u

namespace Group

/-! ### 1. Three-way characterization of left-orderability -/

section LeftOrderableTFAE

/-- Three-way characterization of left-orderability for a group `G`:
1. `G` is left-orderable (`Group.IsLeftOrderable G`),
2. `G` admits a left positive cone (`∃ P : Set G, Group.IsLeftPositiveCone P`),
3. `G` embeds into `Ω ≃o Ω` for some linearly ordered set `Ω` in the same universe as `G`. -/
theorem isLeftOrderable_tfae (G : Type u) [Group G] :
    List.TFAE
      [ Group.IsLeftOrderable G
      , ∃ P : Set G, Group.IsLeftPositiveCone P
      , ∃ (Ω : Type u) (_ : LinearOrder Ω) (φ : G →* (Ω ≃o Ω)), Function.Injective φ ] := by
  tfae_have 1 → 2 := Group.isLeftOrderable_iff_exists_leftPositiveCone.mp
  tfae_have 2 → 3 := fun ⟨P, hP⟩ ↦ by
    let l : LinearOrder G := hP.linearOrder
    let _ := l; have _ : MulLeftStrictMono G := hP.mulLeftStrictMono
    let φ : G →* (G ≃o G) :=
      { toFun := fun g ↦
          { toFun := (g * ·), invFun := (g⁻¹ * ·)
            left_inv := inv_mul_cancel_left g, right_inv := mul_inv_cancel_left g
            map_rel_iff' := fun {a b} ↦ by
              change g * a ≤ g * b ↔ a ≤ b
              refine ⟨fun h ↦ h.lt_or_eq.elim (fun hlt ↦ ?_) (fun heq ↦ (mul_left_cancel heq).le),
                fun h ↦ h.lt_or_eq.elim (fun hlt ↦ (mul_lt_mul_right hlt g).le) (· ▸ le_rfl)⟩
              have hlt' : a < b := by simpa using mul_lt_mul_right hlt g⁻¹
              exact hlt'.le }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ ↦ by ext x; simp [mul_assoc] }
    refine ⟨G, l, φ, fun g₁ g₂ h ↦ ?_⟩
    simpa [φ] using DFunLike.congr_fun h 1
  tfae_have 3 → 1 := fun ⟨_, lΩ, φ, hφ⟩ ↦ by
    let _ := lΩ; exact Group.IsLeftOrderable.of_injective_orderIso φ hφ
  tfae_finish

end LeftOrderableTFAE

/-! ### 2. The compact Polish space of left-orderings on `Group.LeftPositiveCone G` -/

namespace LeftPositiveCone

section Topology

variable {G : Type*} [Group G]

/-- Strict inequality in `P.toLinearOrder` holds iff `a⁻¹ * b ∈ P`. -/
theorem toLinearOrder_lt_iff (P : LeftPositiveCone G) (a b : G) :
    P.toLinearOrder.lt a b ↔ a⁻¹ * b ∈ P := by
  let _ := P.toLinearOrder; have _ : MulLeftMono G := P.mulLeftMono_toLinearOrder
  conv_rhs => rw [← P.ofLinearOrder_toLinearOrder]
  rw [LeftPositiveCone.mem_ofLinearOrder_iff]
  exact lt_inv_mul_iff_lt.symm

/-- Indicator map embedding `LeftPositiveCone G` into `G → Bool` via
`P ↦ (g ↦ decide (g ∈ P))`. -/
@[expose] noncomputable def toBoolFun (P : LeftPositiveCone G) : G → Bool :=
  fun g ↦ @decide (g ∈ P) (Classical.propDecidable _)

/-- Definitional unfolding of `LeftPositiveCone.toBoolFun`. -/
theorem toBoolFun_def (P : LeftPositiveCone G) :
    P.toBoolFun = fun g ↦ @decide (g ∈ P) (Classical.propDecidable _) := rfl

@[simp, grind =]
theorem toBoolFun_eq_true_iff (P : LeftPositiveCone G) (g : G) :
    P.toBoolFun g = true ↔ g ∈ P := by simp [toBoolFun_def]

@[simp, grind =]
theorem toBoolFun_eq_false_iff (P : LeftPositiveCone G) (g : G) :
    P.toBoolFun g = false ↔ g ∉ P := by simp [toBoolFun_def]

/-- The indicator map `LeftPositiveCone.toBoolFun : LeftPositiveCone G → (G → Bool)` is injective.
-/
theorem toBoolFun_injective : Function.Injective (toBoolFun (G := G)) := fun _ _ h ↦
  SetLike.ext fun g ↦ by rw [← toBoolFun_eq_true_iff, ← toBoolFun_eq_true_iff, h]

/-- The Cantor topology on `LeftPositiveCone G`, induced from `G → Bool` along `toBoolFun`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (LeftPositiveCone G) :=
  TopologicalSpace.induced toBoolFun inferInstance

/-- The Borel measurable space on `LeftPositiveCone G`, generated by its Cantor topology. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (LeftPositiveCone G) :=
  borel (LeftPositiveCone G)

/-- `LeftPositiveCone G` is a `BorelSpace`. -/
instance instBorelSpace : BorelSpace (LeftPositiveCone G) := ⟨rfl⟩

/-- `LeftPositiveCone.toBoolFun` is topologically inducing. -/
theorem isInducing_toBoolFun : IsInducing (toBoolFun (G := G)) := ⟨rfl⟩

/-- `LeftPositiveCone.toBoolFun` is a topological embedding. -/
theorem isEmbedding_toBoolFun : IsEmbedding (toBoolFun (G := G)) :=
  ⟨isInducing_toBoolFun, toBoolFun_injective⟩

/-- `LeftPositiveCone.toBoolFun` is continuous. -/
@[fun_prop]
theorem continuous_toBoolFun : Continuous (toBoolFun (G := G)) :=
  isInducing_toBoolFun.continuous

private lemma continuous_toBoolFun_eval {X : Type*} [TopologicalSpace X]
    (f : X → LeftPositiveCone G) (hf : ∀ g : G, Continuous fun x ↦ (f x).toBoolFun g) :
    Continuous f := isInducing_toBoolFun.continuous_iff.mpr (continuous_pi hf)

private lemma toBoolFun_comp_eq_of_iff {H : Type*} [Group H]
    (f : LeftPositiveCone H → LeftPositiveCone G) (g : G) (h : H)
    (hiff : ∀ P : LeftPositiveCone H, g ∈ f P ↔ h ∈ P) :
    (fun P ↦ (f P).toBoolFun g) = (fun P ↦ P.toBoolFun h) := by
  funext P
  by_cases hh : h ∈ P
  · rw [(toBoolFun_eq_true_iff _ g).mpr ((hiff P).mpr hh), (toBoolFun_eq_true_iff P h).mpr hh]
  · rw [(toBoolFun_eq_false_iff _ g).mpr (mt (hiff P).mp hh), (toBoolFun_eq_false_iff P h).mpr hh]

private lemma range_toBoolFun_eq :
    Set.range (toBoolFun (G := G)) =
      {f : G → Bool | f 1 = false} ∩
        (⋂ a : G, ⋂ b : G, {f : G → Bool | f a = true → f b = true → f (a * b) = true}) ∩
        (⋂ g : G, {f : G → Bool | g ≠ 1 → f g = true ∨ f g⁻¹ = true}) := by
  ext f
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, rfl⟩
    refine ⟨⟨by simp, fun a b ha hb ↦ ?_⟩, fun g hg ↦ ?_⟩
    · rw [toBoolFun_eq_true_iff] at ha hb ⊢; exact P.mul_mem ha hb
    · rcases P.trichotomy g with rfl | hpos | hneg
      · exact (hg rfl).elim
      · exact Or.inl ((toBoolFun_eq_true_iff P g).mpr hpos)
      · exact Or.inr ((toBoolFun_eq_true_iff P g⁻¹).mpr hneg)
  · rintro ⟨⟨h1, hmul⟩, htot⟩
    let P : LeftPositiveCone G :=
      { carrier := {g : G | f g = true}
        mul_mem' := fun {a b} ha hb ↦ hmul a b ha hb
        one_notMem' := fun h ↦ by simp [h1] at h
        trichotomy' := fun g ↦ by
          by_cases hg : g = 1
          · exact Or.inl hg
          · exact Or.inr (htot g hg) }
    refine ⟨P, funext fun g ↦ ?_⟩
    cases hfg : f g
    · exact (toBoolFun_eq_false_iff P g).mpr (by change f g ≠ true; simp [hfg])
    · exact (toBoolFun_eq_true_iff P g).mpr (by change f g = true; exact hfg)

/-- The image of `LeftPositiveCone.toBoolFun` is closed in the product space `G → Bool`. -/
theorem isClosed_range_toBoolFun : IsClosed (Set.range (toBoolFun (G := G))) := by
  rw [range_toBoolFun_eq]
  refine ((isClosed_eq (continuous_apply 1) continuous_const).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have heq : {f : G → Bool | f a = true → f b = true → f (a * b) = true} =
        {f : G → Bool | f a = false} ∪ {f : G → Bool | f b = false} ∪
          {f : G → Bool | f (a * b) = true} := by
      ext f; simp only [Set.mem_union, Set.mem_ofPred_eq]
      cases hfa : f a <;> cases hfb : f b <;> cases hfab : f (a * b) <;> simp
    rw [heq]
    exact ((isClosed_eq (continuous_apply a) continuous_const).union
      (isClosed_eq (continuous_apply b) continuous_const)).union
      (isClosed_eq (continuous_apply (a * b)) continuous_const)
  · refine isClosed_iInter fun g ↦ ?_
    by_cases hg : g = 1
    · convert isClosed_univ using 1; ext f; simp [hg]
    · have heq : {f : G → Bool | g ≠ 1 → f g = true ∨ f g⁻¹ = true} =
          {f : G → Bool | f g = true} ∪ {f : G → Bool | f g⁻¹ = true} := by ext f; simp [hg]
      rw [heq]
      exact (isClosed_eq (continuous_apply g) continuous_const).union
        (isClosed_eq (continuous_apply g⁻¹) continuous_const)

/-- `LeftPositiveCone.toBoolFun` is a closed topological embedding into `G → Bool`. -/
theorem isClosedEmbedding_toBoolFun : IsClosedEmbedding (toBoolFun (G := G)) :=
  ⟨isEmbedding_toBoolFun, isClosed_range_toBoolFun⟩

/-- `LeftPositiveCone G` is a compact topological space. -/
instance instCompactSpace : CompactSpace (LeftPositiveCone G) :=
  isClosedEmbedding_toBoolFun.compactSpace

/-- `LeftPositiveCone G` is a Hausdorff (`T2`) space. -/
instance instT2Space : T2Space (LeftPositiveCone G) :=
  isEmbedding_toBoolFun.t2Space

/-- `LeftPositiveCone G` is totally disconnected. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (LeftPositiveCone G) :=
  isEmbedding_toBoolFun.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- For a countable group `G`, `LeftPositiveCone G` has a second-countable topology. -/
instance instSecondCountableTopology [Countable G] :
    SecondCountableTopology (LeftPositiveCone G) :=
  isEmbedding_toBoolFun.secondCountableTopology

/-- For a countable group `G`, `LeftPositiveCone G` is a Polish space. -/
instance instPolishSpace [Countable G] : PolishSpace (LeftPositiveCone G) :=
  isClosedEmbedding_toBoolFun.polishSpace

/-- For a countable group `G`, `LeftPositiveCone G` is a standard Borel space. -/
instance instStandardBorelSpace [Countable G] : StandardBorelSpace (LeftPositiveCone G) :=
  inferInstance

/-- Subbasic clopen set `U_g = {P : LeftPositiveCone G | g ∈ P}` of left-orderings making `g`
strictly positive. -/
@[expose] def basicOpen (g : G) : Set (LeftPositiveCone G) := {P : LeftPositiveCone G | g ∈ P}

/-- Definitional unfolding of `LeftPositiveCone.basicOpen`. -/
theorem basicOpen_def (g : G) : basicOpen g = {P : LeftPositiveCone G | g ∈ P} := rfl

@[simp, grind =]
theorem mem_basicOpen_iff {g : G} {P : LeftPositiveCone G} : P ∈ basicOpen g ↔ g ∈ P := Iff.rfl

@[simp, grind =]
theorem basicOpen_one : basicOpen (1 : G) = ∅ := by ext P; simp

/-- For `g ≠ 1`, the complement of `basicOpen g` is `basicOpen g⁻¹`. -/
theorem compl_basicOpen {g : G} (hg : g ≠ 1) : (basicOpen g)ᶜ = basicOpen g⁻¹ := by
  ext P; simp only [Set.mem_compl_iff, mem_basicOpen_iff]
  exact ⟨fun h ↦ (P.trichotomy g).elim (fun h1 ↦ (hg h1).elim) (·.resolve_left h),
    fun hinv hpos ↦ P.inv_notMem hpos hinv⟩

/-- Every subbasic set `LeftPositiveCone.basicOpen g` is clopen. -/
theorem isClopen_basicOpen (g : G) : IsClopen (basicOpen g) := by
  have heq : basicOpen g = (fun P : LeftPositiveCone G ↦ P.toBoolFun g) ⁻¹' {true} := by
    ext P; simp
  rw [heq]
  exact (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply g).comp continuous_toBoolFun)

/-- Every subbasic set `LeftPositiveCone.basicOpen g` is open. -/
theorem isOpen_basicOpen (g : G) : IsOpen (basicOpen g) := (isClopen_basicOpen g).isOpen

/-- Every subbasic set `LeftPositiveCone.basicOpen g` is closed. -/
theorem isClosed_basicOpen (g : G) : IsClosed (basicOpen g) := (isClopen_basicOpen g).isClosed

/-- Every finite intersection `⋂ g ∈ s, basicOpen g` is clopen. -/
theorem isClopen_finset_inter_basicOpen (s : Finset G) : IsClopen (⋂ g ∈ s, basicOpen g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isClopen_univ]
  | @insert a s _ ih =>
    have heq : (⋂ g ∈ insert a s, basicOpen g) = basicOpen a ∩ (⋂ g ∈ s, basicOpen g) := by
      ext P; simp
    rw [heq]; exact (isClopen_basicOpen a).inter ih

/-- Finite intersections of subbasic sets `basicOpen g` form a topological basis for
`LeftPositiveCone G`. -/
theorem isTopologicalBasis_finset_inter_basicOpen :
    TopologicalSpace.IsTopologicalBasis
      {U : Set (LeftPositiveCone G) | ∃ s : Finset G, U = ⋂ g ∈ s, basicOpen g} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨s, rfl⟩; exact (isClopen_finset_inter_basicOpen s).isOpen) ?_
  intro P V hPV hV
  have hnhds : V ∈ Filter.comap toBoolFun (𝓝 P.toBoolFun) := by
    rw [← isInducing_toBoolFun.nhds_eq_comap]; exact hV.mem_nhds hPV
  rcases Filter.mem_comap.mp hnhds with ⟨W, hW, hWV⟩
  rw [nhds_pi] at hW
  rcases Filter.mem_pi.mp hW with ⟨I, hI, t, ht, hIt⟩
  classical
  let F : Finset G := hI.toFinset
  let s : Finset G := (F.filter (· ∈ P)) ∪ (F.filter (fun g ↦ g⁻¹ ∈ P)).image Inv.inv
  refine ⟨⋂ g ∈ s, basicOpen g, ⟨s, rfl⟩, ?_, fun Q hQ ↦ hWV (hIt fun g hgI ↦ ?_)⟩
  · simp only [Set.mem_iInter, mem_basicOpen_iff]
    intro g hgs
    rcases Finset.mem_union.mp hgs with hgPos | hgNeg
    · exact (Finset.mem_filter.mp hgPos).2
    · rcases Finset.mem_image.mp hgNeg with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
  · have hgF : g ∈ F := hI.mem_toFinset.mpr hgI
    have heq : Q.toBoolFun g = P.toBoolFun g := by
      rcases P.trichotomy g with rfl | hpos | hneg
      · rw [(toBoolFun_eq_false_iff Q 1).mpr Q.one_notMem,
          (toBoolFun_eq_false_iff P 1).mpr P.one_notMem]
      · have hQg : g ∈ Q := (Set.mem_iInter₂.mp hQ) g
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgF, hpos⟩))
        rw [(toBoolFun_eq_true_iff Q g).mpr hQg, (toBoolFun_eq_true_iff P g).mpr hpos]
      · have hQg' : g⁻¹ ∈ Q := (Set.mem_iInter₂.mp hQ) g⁻¹ (Finset.mem_union_right _
          (Finset.mem_image_of_mem Inv.inv (Finset.mem_filter.mpr ⟨hgF, hneg⟩)))
        rw [(toBoolFun_eq_false_iff Q g).mpr (fun hgQ ↦ Q.inv_notMem hgQ hQg'),
          (toBoolFun_eq_false_iff P g).mpr (fun hgP ↦ P.inv_notMem hgP hneg)]
    exact heq ▸ mem_of_mem_nhds (ht g)

/-- Neighborhood basis characterization in `LeftPositiveCone G`: `U ∈ 𝓝 P` iff there is a finite
subset `s ⊆ P` whose basic clopen intersection `⋂ g ∈ s, basicOpen g` is contained in `U`. -/
theorem mem_nhds_iff_exists_finset_basicOpen {P : LeftPositiveCone G}
    {U : Set (LeftPositiveCone G)} :
    U ∈ 𝓝 P ↔ ∃ s : Finset G, (∀ g ∈ s, g ∈ P) ∧ (⋂ g ∈ s, basicOpen g) ⊆ U := by
  rw [isTopologicalBasis_finset_inter_basicOpen.mem_nhds_iff]
  exact ⟨fun ⟨_, ⟨s, rfl⟩, hPs, hsU⟩ ↦ ⟨s, fun g hg ↦ Set.mem_iInter₂.mp hPs g hg, hsU⟩,
    fun ⟨s, hsP, hsU⟩ ↦ ⟨⋂ g ∈ s, basicOpen g, ⟨s, rfl⟩, Set.mem_iInter₂.mpr hsP, hsU⟩⟩

end Topology

/-! ### 3. Conjugacy $G$-action, $E_{\mathsf{lo}}(G)$, order reversal, and the free part -/

section ConjugacyAndFreePart

variable {G : Type*} [Group G]

/-- Left conjugacy action of `g : G` on a left-positive cone `P`, sending `P` to `g P g⁻¹`
with carrier `{x : G | g⁻¹ * x * g ∈ P}`. -/
@[expose] def conjAct (g : G) (P : LeftPositiveCone G) : LeftPositiveCone G where
  carrier := {x : G | g⁻¹ * x * g ∈ P}
  mul_mem' {a b} ha hb := by
    change g⁻¹ * (a * b) * g ∈ P
    exact (by group : (g⁻¹ * a * g) * (g⁻¹ * b * g) = g⁻¹ * (a * b) * g) ▸ P.mul_mem ha hb
  one_notMem' := by change g⁻¹ * 1 * g ∉ P; simp
  trichotomy' x := (P.trichotomy (g⁻¹ * x * g)).elim
    (fun h1 ↦ Or.inl (by
      calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [h1]
        _ = 1 := by group))
    fun h ↦ h.elim (Or.inr ∘ Or.inl) fun hneg ↦
      Or.inr (Or.inr (by
        change g⁻¹ * x⁻¹ * g ∈ P
        exact (by group : (g⁻¹ * x * g)⁻¹ = g⁻¹ * x⁻¹ * g) ▸ hneg))

/-- Definitional unfolding of `LeftPositiveCone.conjAct`. -/
theorem conjAct_def (g : G) (P : LeftPositiveCone G) :
    (conjAct g P : Set G) = {x : G | g⁻¹ * x * g ∈ P} := rfl

@[simp, grind =]
theorem mem_conjAct_iff {g x : G} {P : LeftPositiveCone G} :
    x ∈ conjAct g P ↔ g⁻¹ * x * g ∈ P := Iff.rfl

/-- `MulAction G (LeftPositiveCone G)` via left conjugation `g • P = conjAct g P`. -/
instance instMulAction : MulAction G (LeftPositiveCone G) where
  smul := conjAct
  one_smul P := SetLike.ext fun x ↦ by change (1 : G)⁻¹ * x * 1 ∈ P ↔ x ∈ P; simp
  mul_smul g₁ g₂ P := SetLike.ext fun x ↦ by
    change (g₁ * g₂)⁻¹ * x * (g₁ * g₂) ∈ P ↔ g₂⁻¹ * (g₁⁻¹ * x * g₁) * g₂ ∈ P
    rw [(by group : (g₁ * g₂)⁻¹ * x * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * x * g₁) * g₂)]

end ConjugacyAndFreePart

section ConjugacyExplicitG

/-- The conjugacy orbit equivalence relation $E_{\mathsf{lo}}(G)$ on `LeftPositiveCone G`. -/
@[expose] def conjSetoid (G : Type*) [Group G] : Setoid (LeftPositiveCone G) :=
  MulAction.orbitRel G (LeftPositiveCone G)

/-- Definitional unfolding of `LeftPositiveCone.conjSetoid`. -/
theorem conjSetoid_def (G : Type*) [Group G] :
    conjSetoid G = MulAction.orbitRel G (LeftPositiveCone G) := rfl

/-- The free part $\mathrm{LO}((G)) = \{P \in \mathrm{LO}(G) \mid \forall g \ne 1,\,
g \cdot P \ne P\}$ of the conjugacy action on `LeftPositiveCone G`. -/
@[expose] def freePart (G : Type*) [Group G] : Set (LeftPositiveCone G) :=
  {P : LeftPositiveCone G | ∀ g : G, g ≠ 1 → g • P ≠ P}

/-- Definitional unfolding of `LeftPositiveCone.freePart`. -/
theorem freePart_def (G : Type*) [Group G] :
    freePart G = {P : LeftPositiveCone G | ∀ g : G, g ≠ 1 → g • P ≠ P} := rfl

end ConjugacyExplicitG

section ConjugacyProperties

variable {G : Type*} [Group G]

@[simp, grind =]
theorem mem_smul_iff {g x : G} {P : LeftPositiveCone G} : x ∈ g • P ↔ g⁻¹ * x * g ∈ P := Iff.rfl

@[simp, grind =]
theorem preimage_smul_basicOpen (g x : G) :
    (fun P : LeftPositiveCone G ↦ g • P) ⁻¹' basicOpen x = basicOpen (g⁻¹ * x * g) := by
  ext P; simp

/-- Conjugation by each fixed `g : G` is continuous on `LeftPositiveCone G`. -/
instance instContinuousConstSMul : ContinuousConstSMul G (LeftPositiveCone G) where
  continuous_const_smul g := continuous_toBoolFun_eval (fun P ↦ g • P) fun x ↦ by
    rw [toBoolFun_comp_eq_of_iff (g • ·) x (g⁻¹ * x * g) fun _ ↦ mem_smul_iff]
    exact (continuous_apply (g⁻¹ * x * g)).comp continuous_toBoolFun

/-- With the discrete topology on `G`, the conjugacy action `G × LeftPositiveCone G →
LeftPositiveCone G` is jointly continuous. -/
instance instContinuousSMul [TopologicalSpace G] [DiscreteTopology G] :
    ContinuousSMul G (LeftPositiveCone G) where
  continuous_smul := continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g

@[simp, grind =]
theorem conjSetoid_iff {P Q : LeftPositiveCone G} : conjSetoid G P Q ↔ ∃ g : G, g • P = Q := by
  change P ∈ MulAction.orbit G Q ↔ _
  rw [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

/-- For any countable group `G`, the conjugacy orbit equivalence relation $E_{\mathsf{lo}}(G)$ on
`LeftPositiveCone G` is a countable Borel equivalence relation. -/
theorem isCountableBorel_conjSetoid [Countable G] : (conjSetoid G).IsCountableBorel :=
  conjSetoid_def G ▸ Setoid.instIsCountableBorelOrbitRel

/-- The opposite (reversed) left-positive cone `P.opposite = P⁻¹ = {x : G | x⁻¹ ∈ P}`. -/
@[expose] def opposite (P : LeftPositiveCone G) : LeftPositiveCone G where
  carrier := {x : G | x⁻¹ ∈ P}
  mul_mem' {a b} ha hb := by change (a * b)⁻¹ ∈ P; rw [mul_inv_rev]; exact P.mul_mem hb ha
  one_notMem' := by change (1 : G)⁻¹ ∉ P; simp
  trichotomy' x := (P.trichotomy x).elim Or.inl fun h ↦
    h.elim (fun hpos ↦ Or.inr (Or.inr (by change (x⁻¹)⁻¹ ∈ P; simpa using hpos))) (Or.inr ∘ Or.inl)

/-- Definitional unfolding of `LeftPositiveCone.opposite`. -/
theorem opposite_def (P : LeftPositiveCone G) : (P.opposite : Set G) = {x : G | x⁻¹ ∈ P} := rfl

@[simp, grind =]
theorem mem_opposite_iff {P : LeftPositiveCone G} {x : G} : x ∈ P.opposite ↔ x⁻¹ ∈ P := Iff.rfl

@[simp, grind =]
theorem opposite_opposite (P : LeftPositiveCone G) : P.opposite.opposite = P :=
  SetLike.ext fun _ ↦ by simp

@[simp, grind =]
theorem smul_opposite (g : G) (P : LeftPositiveCone G) : g • P.opposite = (g • P).opposite :=
  SetLike.ext fun x ↦ by simp [(by group : (g⁻¹ * x * g)⁻¹ = g⁻¹ * x⁻¹ * g)]

/-- Order reversal `P ↦ P.opposite` is continuous on `LeftPositiveCone G`. -/
@[fun_prop]
theorem continuous_opposite : Continuous (opposite (G := G)) :=
  continuous_toBoolFun_eval opposite fun x ↦ by
    rw [toBoolFun_comp_eq_of_iff opposite x x⁻¹ fun _ ↦ mem_opposite_iff]
    exact (continuous_apply x⁻¹).comp continuous_toBoolFun

end ConjugacyProperties

/-- Order reversal `P ↦ P.opposite` as a homeomorphism of `LeftPositiveCone G`. -/
@[expose] noncomputable def oppositeHomeomorph (G : Type*) [Group G] :
    LeftPositiveCone G ≃ₜ LeftPositiveCone G where
  toFun := opposite
  invFun := opposite
  left_inv := opposite_opposite
  right_inv := opposite_opposite
  continuous_toFun := continuous_opposite
  continuous_invFun := continuous_opposite

section ConjugacyAndFreePartTwo

variable {G : Type*} [Group G]

@[simp, grind =]
theorem oppositeHomeomorph_apply (P : LeftPositiveCone G) :
    oppositeHomeomorph G P = P.opposite := rfl

@[simp, grind =]
theorem oppositeHomeomorph_symm_apply (P : LeftPositiveCone G) :
    (oppositeHomeomorph G).symm P = P.opposite := rfl

@[simp, grind =]
theorem mem_freePart_iff {P : LeftPositiveCone G} :
    P ∈ freePart G ↔ ∀ g : G, g ≠ 1 → g • P ≠ P := Iff.rfl

/-- Elementwise characterization of `P ∈ freePart G`: for every `g ≠ 1`, there exists `x ∈ P` such
that `g⁻¹ * x * g ∉ P`. -/
theorem mem_freePart_iff_inv_conj {P : LeftPositiveCone G} :
    P ∈ freePart G ↔ ∀ g : G, g ≠ 1 → ∃ x ∈ P, g⁻¹ * x * g ∉ P := by
  rw [mem_freePart_iff]
  refine forall₂_congr fun g _ ↦ ⟨fun hne ↦ ?_, fun ⟨x, hxP, hxnot⟩ heq ↦ hxnot ?_⟩
  · by_contra hsub; push Not at hsub
    refine hne (SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, hsub x⟩)
    by_contra hxnot
    have hx1 : x ≠ 1 := fun h1 ↦ (g • P).one_notMem (h1 ▸ hx)
    have hxinv : x⁻¹ ∈ P := (P.trichotomy x).elim (fun h ↦ (hx1 h).elim) (·.resolve_left hxnot)
    exact P.inv_notMem hx ((by group : (g⁻¹ * x * g)⁻¹ = g⁻¹ * x⁻¹ * g) ▸ hsub x⁻¹ hxinv)
  · exact show x ∈ g • P from heq.symm ▸ hxP

/-- On a nontrivial group `G`, every cone `P ∈ freePart G` has infinite conjugacy orbit. -/
theorem infinite_orbit_of_mem_freePart [Nontrivial G] {P : LeftPositiveCone G}
    (hP : P ∈ freePart G) : (MulAction.orbit G P).Infinite := by
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  have hLO : Group.IsLeftOrderable G :=
    Group.isLeftOrderable_iff_nonempty_leftPositiveCone.mpr ⟨P⟩
  have hpow_inj : Function.Injective (fun n : ℕ ↦ a ^ n) := fun m n hmn ↦ by
    dsimp only at hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : a ^ m * a ^ (n - m) = a ^ m * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hmn]
      exact ha (hLO.pow_eq_one (Nat.sub_ne_zero_of_lt hlt) (mul_left_cancel h1))
    · have h1 : a ^ n * a ^ (m - n) = a ^ n * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hmn]
      exact ha (hLO.pow_eq_one (Nat.sub_ne_zero_of_lt hgt) (mul_left_cancel h1))
  have horb_inj : Function.Injective (fun n : ℕ ↦ a ^ n • P) := fun m n hmn ↦ by
    dsimp only at hmn; apply hpow_inj; dsimp only; by_contra hne
    exact hP ((a ^ m)⁻¹ * a ^ n) (fun h1 ↦ hne (inv_mul_eq_one.mp h1))
      (by rw [mul_smul, inv_smul_eq_iff, hmn])
  exact (Set.infinite_range_of_injective horb_inj).mono
    (Set.range_subset_iff.mpr fun n ↦ ⟨a ^ n, rfl⟩)

/-- **Free-part condensation lemma**: on any nontrivial group `G`, every left-positive cone
`P ∈ freePart G` is a limit point of its punctured conjugacy orbit `orbit G P \ {P}`. -/
theorem clusterPt_orbit_of_mem_freePart [Nontrivial G] {P : LeftPositiveCone G}
    (hP : P ∈ freePart G) :
    ClusterPt P (Filter.principal (MulAction.orbit G P \ {P})) := by
  rw [clusterPt_principal_iff]
  intro U hU
  obtain ⟨s, hsP, hsU⟩ := mem_nhds_iff_exists_finset_basicOpen.mp hU
  by_cases hs : s.Nonempty
  · let _ : LinearOrder G := P.toLinearOrder
    let m : G := s.min' hs
    have hmP : m ∈ P := hsP m (Finset.min'_mem s hs)
    refine ⟨m • P, hsU (Set.mem_iInter₂.mpr fun g hgs ↦ ?_), ⟨m, rfl⟩,
      fun heq ↦ hP m (fun h1 ↦ P.one_notMem (h1 ▸ hmP)) heq⟩
    rw [mem_basicOpen_iff, mem_smul_iff]
    have hmg : m ≤ g := Finset.min'_le s g hgs
    rcases hmg.lt_or_eq with hlt | heq
    · exact P.mul_mem ((toLinearOrder_lt_iff P m g).mp hlt) hmP
    · simpa [heq] using hmP
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact ⟨g • P, hsU (by simp [hs]), ⟨g, rfl⟩, fun heq ↦ hP g hg heq⟩

/-- Restriction of a left-positive cone `P` on `G` to a subgroup `H ≤ G`. -/
@[expose] def restrict (P : LeftPositiveCone G) (H : Subgroup G) : LeftPositiveCone H :=
  P.comap H.subtype H.subtype_injective

/-- Definitional unfolding of `LeftPositiveCone.restrict`. -/
theorem restrict_def (P : LeftPositiveCone G) (H : Subgroup G) :
    P.restrict H = P.comap H.subtype H.subtype_injective := rfl

@[simp, grind =]
theorem mem_restrict_iff {P : LeftPositiveCone G} {H : Subgroup G} {x : H} :
    x ∈ P.restrict H ↔ (x : G) ∈ P := mem_comap_iff

/-- Restriction `P ↦ P.restrict H` is continuous. -/
@[fun_prop]
theorem continuous_restrict (H : Subgroup G) :
    Continuous (fun P : LeftPositiveCone G ↦ P.restrict H) :=
  continuous_toBoolFun_eval (fun P : LeftPositiveCone G ↦ P.restrict H) fun x ↦ by
    rw [toBoolFun_comp_eq_of_iff (fun P : LeftPositiveCone G ↦ P.restrict H) x (x : G)
      fun _ ↦ mem_restrict_iff]
    exact (continuous_apply (x : G)).comp continuous_toBoolFun

@[simp, grind =]
theorem restrict_smul {H : Subgroup G} (h : H) (P : LeftPositiveCone G) :
    ((h : G) • P).restrict H = h • P.restrict H := SetLike.ext fun _ ↦ by simp

end ConjugacyAndFreePartTwo

section MulEquivTransport

variable {G H : Type*} [Group G] [Group H]

/-- Pulling back left-positive cones along an injective homomorphism is continuous. -/
@[fun_prop]
theorem continuous_comap (φ : G →* H) (hφ : Function.Injective φ) :
    Continuous (fun Q : LeftPositiveCone H ↦ Q.comap φ hφ) :=
  continuous_toBoolFun_eval (fun Q : LeftPositiveCone H ↦ Q.comap φ hφ) fun g ↦ by
    rw [toBoolFun_comp_eq_of_iff (fun Q : LeftPositiveCone H ↦ Q.comap φ hφ) g (φ g)
      fun _ ↦ mem_comap_iff]
    exact (continuous_apply (φ g)).comp continuous_toBoolFun

/-- Transporting left-positive cones across a group isomorphism `e : G ≃* H` as a homeomorphism
`LeftPositiveCone G ≃ₜ LeftPositiveCone H`. -/
@[expose] noncomputable def ofMulEquiv (e : G ≃* H) : LeftPositiveCone G ≃ₜ LeftPositiveCone H where
  toFun P := P.comap e.symm.toMonoidHom e.symm.injective
  invFun Q := Q.comap e.toMonoidHom e.injective
  left_inv _ := SetLike.ext fun _ ↦ by simp
  right_inv _ := SetLike.ext fun _ ↦ by simp
  continuous_toFun := continuous_comap e.symm.toMonoidHom e.symm.injective
  continuous_invFun := continuous_comap e.toMonoidHom e.injective

@[simp, grind =]
theorem mem_ofMulEquiv_iff (e : G ≃* H) {P : LeftPositiveCone G} {h : H} :
    h ∈ ofMulEquiv e P ↔ e.symm h ∈ P := mem_comap_iff

@[simp, grind =]
theorem mem_ofMulEquiv_symm_iff (e : G ≃* H) {Q : LeftPositiveCone H} {g : G} :
    g ∈ (ofMulEquiv e).symm Q ↔ e g ∈ Q := mem_comap_iff

@[simp, grind =]
theorem ofMulEquiv_smul (e : G ≃* H) (g : G) (P : LeftPositiveCone G) :
    ofMulEquiv e (g • P) = e g • ofMulEquiv e P :=
  SetLike.ext fun _ ↦ by
    simp only [mem_ofMulEquiv_iff, mem_smul_iff, map_mul, map_inv, MulEquiv.symm_apply_apply]

/-- `LeftPositiveCone.ofMulEquiv e` transports the conjugacy orbit equivalence relation
`conjSetoid`. -/
theorem conjSetoid_ofMulEquiv_iff (e : G ≃* H) {P Q : LeftPositiveCone G} :
    conjSetoid H (ofMulEquiv e P) (ofMulEquiv e Q) ↔ conjSetoid G P Q := by
  simp only [conjSetoid_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨e.symm h, (ofMulEquiv e).injective (by
      rw [ofMulEquiv_smul, e.apply_symm_apply, hh])⟩,
    fun ⟨g, hg⟩ ↦ ⟨e g, by rw [← ofMulEquiv_smul, hg]⟩⟩

/-- `LeftPositiveCone.ofMulEquiv e` preserves membership in the free part `freePart`. -/
theorem ofMulEquiv_mem_freePart_iff (e : G ≃* H) {P : LeftPositiveCone G} :
    ofMulEquiv e P ∈ freePart H ↔ P ∈ freePart G := by
  simp only [mem_freePart_iff]
  exact ⟨fun hH g hg heq ↦
      hH (e g) (fun h1 ↦ hg (e.injective (h1.trans (map_one e).symm)))
        (by rw [← ofMulEquiv_smul, heq]),
    fun hG h hh heq ↦
      hG (e.symm h) (fun h1 ↦ hh (e.symm.injective (h1.trans (map_one e.symm).symm)))
        ((ofMulEquiv e).injective (by rw [ofMulEquiv_smul, e.apply_symm_apply, heq]))⟩

end MulEquivTransport

end LeftPositiveCone

end Group

/-! ### 4. Convex and left-relatively convex subgroups & lexicographic extension -/

namespace Subgroup

section ConvexSubgroups

variable {G : Type*} [Group G]

/-- A subgroup `C ≤ G` is **convex** for a left-positive cone `P` (`C.IsConvexFor P`) if
whenever `a, c ∈ C` and `a <_P b <_P c`, we have `b ∈ C`. -/
@[expose] def IsConvexFor (P : Group.LeftPositiveCone G) (C : Subgroup G) : Prop :=
  ∀ ⦃a b c : G⦄, a ∈ C → c ∈ C → P.toLinearOrder.lt a b → P.toLinearOrder.lt b c → b ∈ C

/-- Definitional unfolding of `Subgroup.IsConvexFor`. -/
theorem isConvexFor_def (P : Group.LeftPositiveCone G) (C : Subgroup G) :
    C.IsConvexFor P =
      (∀ ⦃a b c : G⦄, a ∈ C → c ∈ C → P.toLinearOrder.lt a b → P.toLinearOrder.lt b c → b ∈ C) :=
  rfl

@[simp, grind =]
theorem isConvexFor_iff {P : Group.LeftPositiveCone G} {C : Subgroup G} :
    C.IsConvexFor P ↔
      ∀ ⦃a b c : G⦄, a ∈ C → c ∈ C → P.toLinearOrder.lt a b → P.toLinearOrder.lt b c → b ∈ C :=
  Iff.rfl

/-- A subgroup `C` is convex for `P` if and only if `(C : Set G)` is `Set.OrdConnected` under
`P.toLinearOrder`. -/
theorem isConvexFor_iff_ordConnected {P : Group.LeftPositiveCone G} {C : Subgroup G} :
    C.IsConvexFor P ↔ @Set.OrdConnected G P.toLinearOrder.toPreorder (C : Set G) := by
  let _ := P.toLinearOrder; rw [Set.ordConnected_def]
  refine ⟨fun h a ha c hc b hb ↦ ?_, fun h _ _ _ ha hc hab hbc ↦ h ha hc ⟨hab.le, hbc.le⟩⟩
  rcases hb.1.lt_or_eq with h1 | rfl
  · exact hb.2.lt_or_eq.elim (h ha hc h1) (· ▸ hc)
  · exact ha

/-- Positive-interval characterization of convexity: `C.IsConvexFor P` holds iff every positive
element `x ∈ P` strictly below an element `y ∈ C` belongs to `C`. -/
theorem isConvexFor_iff_pos_interval {P : Group.LeftPositiveCone G} {C : Subgroup G} :
    C.IsConvexFor P ↔ ∀ x ∈ P, ∀ y ∈ C, P.toLinearOrder.lt x y → x ∈ C := by
  let _ := P.toLinearOrder; have _ : MulLeftMono G := P.mulLeftMono_toLinearOrder
  rw [isConvexFor_iff_ordConnected, TauCeti.ConvexSubgroup.ordConnected_coe_iff_one_le]
  refine ⟨fun h x hxP y hyC hxy ↦ h hyC ((P.toLinearOrder_lt_iff 1 x).mpr (by simpa)).le hxy.le,
    fun h y hyC x h1x hxy ↦ ?_⟩
  rcases h1x.lt_or_eq with h1lt | rfl
  · exact hxy.lt_or_eq.elim (h x (by simpa using (P.toLinearOrder_lt_iff 1 x).mp h1lt) y hyC)
      (· ▸ hyC)
  · exact C.one_mem

/-- The trivial subgroup `⊥` is convex for every left-positive cone `P`. -/
theorem isConvexFor_bot (P : Group.LeftPositiveCone G) : (⊥ : Subgroup G).IsConvexFor P := by
  let _ := P.toLinearOrder
  intro _ _ _ ha hc hab hbc
  rw [Subgroup.mem_bot] at ha hc; subst ha; subst hc
  exact False.elim (lt_irrefl (1 : G) (hab.trans hbc))

/-- The whole group `⊤` is convex for every left-positive cone `P`. -/
theorem isConvexFor_top (P : Group.LeftPositiveCone G) : (⊤ : Subgroup G).IsConvexFor P :=
  fun _ _ _ _ _ _ _ ↦ Subgroup.mem_top _

private lemma mul_mem_of_notMem {P : Group.LeftPositiveCone G} {C : Subgroup G}
    (hC : C.IsConvexFor P) {g c : G} (hgP : g ∈ P) (hgC : g ∉ C) (hc : c ∈ C) :
    g * c ∈ P := by
  let _ := P.toLinearOrder
  have hgi_lt_1 : g⁻¹ < 1 := (P.toLinearOrder_lt_iff g⁻¹ 1).mpr (by simpa using hgP)
  have hgi_lt_c : g⁻¹ < c := by
    by_contra hge
    have hgiC : g⁻¹ ∈ C :=
      (isConvexFor_iff_ordConnected.mp hC).out hc C.one_mem ⟨not_lt.mp hge, hgi_lt_1.le⟩
    exact hgC (by simpa using C.inv_mem hgiC)
  simpa using (P.toLinearOrder_lt_iff g⁻¹ c).mp hgi_lt_c

/-- **Convex conjugation claim**: if `C` is convex for `P`, `c ∈ C`, `g ∈ P`, and `g ∉ C`, then
`c⁻¹ * g * c ∈ P` (equivalently `g ∈ c • P`). -/
theorem IsConvexFor.conj_mem_of_notMem {P : Group.LeftPositiveCone G} {C : Subgroup G}
    (hC : C.IsConvexFor P) {c g : G} (hc : c ∈ C) (hgP : g ∈ P) (hgC : g ∉ C) :
    c⁻¹ * g * c ∈ P := by
  let _ := P.toLinearOrder
  have hgcP : g * c ∈ P := mul_mem_of_notMem hC hgP hgC hc
  have hgc_notC : g * c ∉ C := fun hmem ↦ hgC (by simpa using C.mul_mem hmem (C.inv_mem hc))
  have hc_lt_gc : c < g * c := by
    by_contra hge
    rcases (not_lt.mp hge).lt_or_eq with hlt | heq
    · exact hgc_notC (isConvexFor_iff_pos_interval.mp hC (g * c) hgcP c hc hlt)
    · exact hgc_notC (heq.symm ▸ hc)
  simpa [mul_assoc] using (P.toLinearOrder_lt_iff c (g * c)).mp hc_lt_gc

/-- A subgroup `C ≤ G` is **left-relatively convex** (`C.IsRelativelyConvex`) if it is convex with
respect to some left-positive cone `P` on `G`. -/
@[expose] def IsRelativelyConvex (C : Subgroup G) : Prop :=
  ∃ P : Group.LeftPositiveCone G, C.IsConvexFor P

/-- Definitional unfolding of `Subgroup.IsRelativelyConvex`. -/
theorem isRelativelyConvex_def (C : Subgroup G) :
    C.IsRelativelyConvex = ∃ P : Group.LeftPositiveCone G, C.IsConvexFor P := rfl

@[simp, grind =]
theorem isRelativelyConvex_iff {C : Subgroup G} :
    C.IsRelativelyConvex ↔ ∃ P : Group.LeftPositiveCone G, C.IsConvexFor P := Iff.rfl

private lemma ordConnected_leftRel_fiber_of_isConvexFor {P : Group.LeftPositiveCone G}
    {C : Subgroup G} (hC : C.IsConvexFor P) (q : G ⧸ C) :
    @Set.OrdConnected G P.toLinearOrder.toPreorder
      (Quotient.mk (QuotientGroup.leftRel C) ⁻¹' {q}) := by
  let _ := P.toLinearOrder; have _ : MulLeftMono G := P.mulLeftMono_toLinearOrder
  constructor
  induction q using Quotient.inductionOn with | _ b =>
  intro x hx y hy z hz
  have hx' : b⁻¹ * x ∈ C := by simpa using C.inv_mem (QuotientGroup.eq.mp hx)
  have hy' : b⁻¹ * y ∈ C := by simpa using C.inv_mem (QuotientGroup.eq.mp hy)
  have hz_mem : b⁻¹ * z ∈ C :=
    (isConvexFor_iff_ordConnected.mp hC).out hx' hy'
      ⟨(mul_le_mul_iff_left b⁻¹).mpr hz.1, (mul_le_mul_iff_left b⁻¹).mpr hz.2⟩
  exact QuotientGroup.eq.mpr (by simpa using C.inv_mem hz_mem)

/-- Coset-order characterization of left-relatively convex subgroups: `C ≤ G` is left-relatively
convex if and only if `C` is left-orderable and the left coset space `G ⧸ C` admits a linear order
preserved by the left `G`-action. -/
theorem isRelativelyConvex_iff_exists_smulMono_quotient {C : Subgroup G} :
    C.IsRelativelyConvex ↔
      Group.IsLeftOrderable C ∧
        ∃ (l : LinearOrder (G ⧸ C)), ∀ g : G, @StrictMono (G ⧸ C) (G ⧸ C) l.toPreorder l.toPreorder
          (fun q : G ⧸ C ↦ g • q) := by
  classical
  refine ⟨fun ⟨P, hC⟩ ↦ ?_, fun ⟨hCLO, lQ, hlQ⟩ ↦ ?_⟩
  · refine ⟨Group.isLeftOrderable_iff_nonempty_leftPositiveCone.mpr ⟨P.restrict C⟩, ?_⟩
    let _ := P.toLinearOrder; have _ : MulLeftMono G := P.mulLeftMono_toLinearOrder
    have hfib := ordConnected_leftRel_fiber_of_isConvexFor hC
    let lQ : LinearOrder (G ⧸ C) :=
      @Quotient.instLinearOrder G (QuotientGroup.leftRel C) _ hfib (fun _ _ ↦ Classical.dec _)
    refine ⟨lQ, fun g q₁ q₂ hq ↦ ?_⟩
    induction q₁ using Quotient.inductionOn with | _ a =>
    induction q₂ using Quotient.inductionOn with | _ b =>
    change lQ.lt (QuotientGroup.mk (g * a)) (QuotientGroup.mk (g * b))
    have hlt_iff : ∀ x y : G,
        lQ.lt (QuotientGroup.mk x) (QuotientGroup.mk y) ↔ x < y ∧ x⁻¹ * y ∉ C := fun x y ↦ by
      rw [lQ.lt_iff_le_not_ge, @Quotient.mk_le_mk _ (QuotientGroup.leftRel C) _ hfib,
        @Quotient.mk_le_mk _ (QuotientGroup.leftRel C) _ hfib]
      simp only [QuotientGroup.leftRel_apply]
      refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun ⟨hlt, hnotC⟩ ↦ ⟨Or.inl hlt.le, ?_⟩⟩
      · have hnotC : x⁻¹ * y ∉ C := fun hmem ↦ hyx (Or.inr (by simpa using C.inv_mem hmem))
        exact ⟨lt_of_le_of_ne (hxy.resolve_right hnotC) (fun heq ↦ hnotC (by simp [heq])), hnotC⟩
      · rintro (hle | hmem)
        · exact not_le_of_gt hlt hle
        · exact hnotC (by simpa using C.inv_mem hmem)
    obtain ⟨hab, hnotC⟩ := (hlt_iff a b).mp hq
    refine (hlt_iff (g * a) (g * b)).mpr ⟨(mul_lt_mul_iff_left g).mpr hab, ?_⟩
    rwa [(by group : (g * a)⁻¹ * (g * b) = a⁻¹ * b)]
  · obtain ⟨Q⟩ := Group.isLeftOrderable_iff_nonempty_leftPositiveCone.mp hCLO
    let _ := lQ; have hmono : ∀ g : G, StrictMono (fun q : G ⧸ C ↦ g • q) := hlQ
    let o : G ⧸ C := QuotientGroup.mk (1 : G)
    have hmk_eq_o : ∀ g : G, QuotientGroup.mk (s := C) g = o ↔ g ∈ C := fun g ↦ by
      change QuotientGroup.mk g = QuotientGroup.mk (1 : G) ↔ g ∈ C
      rw [QuotientGroup.eq, mul_one, C.inv_mem_iff]
    let P : Group.LeftPositiveCone G :=
      { carrier := {g : G | o < QuotientGroup.mk (s := C) g ∨ ∃ hg : g ∈ C, ⟨g, hg⟩ ∈ Q}
        mul_mem' := fun {a b} ha hb ↦ by
          rcases ha with haQ | ⟨haC, haP⟩ <;> rcases hb with hbQ | ⟨hbC, hbP⟩
          · exact Or.inl (haQ.trans (by simpa [o] using hmono a hbQ))
          · left
            have hxy : QuotientGroup.mk (s := C) (a * b) = a • QuotientGroup.mk (s := C) b := rfl
            rw [hxy, (hmk_eq_o b).mpr hbC]; simpa [o] using haQ
          · left
            have h1 : a • o = o := by simpa [o] using (hmk_eq_o a).mpr haC
            simpa [h1] using hmono a hbQ
          · exact Or.inr ⟨C.mul_mem haC hbC, Q.mul_mem haP hbP⟩
        one_notMem' := by rintro (h1 | ⟨_, hQ⟩); exacts [lt_irrefl _ h1, Q.one_notMem hQ]
        trichotomy' := fun g ↦ by
          rcases lt_trichotomy o (QuotientGroup.mk (s := C) g) with hlt | heq | hgt
          · exact Or.inr (Or.inl (Or.inl hlt))
          · have hgC : g ∈ C := (hmk_eq_o g).mp heq.symm
            exact (Q.trichotomy ⟨g, hgC⟩).elim (fun h1 ↦ Or.inl (congrArg Subtype.val h1))
              (·.elim (fun hpos ↦ Or.inr (Or.inl (Or.inr ⟨hgC, hpos⟩)))
                (fun hneg ↦ Or.inr (Or.inr (Or.inr ⟨C.inv_mem hgC, hneg⟩))))
          · exact Or.inr (Or.inr (Or.inl (by simpa [o] using hmono g⁻¹ hgt))) }
    refine ⟨P, isConvexFor_iff_pos_interval.mpr fun x hxP y hyC hxy ↦ ?_⟩
    rcases hxP with hxQ | ⟨hxC, _⟩
    · rcases (P.toLinearOrder_lt_iff x y).mp hxy with hxyQ | ⟨hxyC, _⟩
      · have h1 : QuotientGroup.mk (s := C) x < QuotientGroup.mk (s := C) y := by
          simpa [o, mul_inv_cancel_left] using hmono x hxyQ
        exact False.elim (lt_asymm hxQ ((hmk_eq_o y).mpr hyC ▸ h1))
      · exact by simpa using C.inv_mem (by simpa using C.mul_mem hxyC (C.inv_mem hyC) : x⁻¹ ∈ C)
    · exact hxC

/-- In a left-orderable group `G`, a subgroup `C ≤ G` is left-relatively convex if and only if
`G ⧸ C` admits a left-`G`-invariant linear order. -/
theorem isRelativelyConvex_iff_exists_smulMono_quotient_of_isLeftOrderable
    (hG : Group.IsLeftOrderable G) {C : Subgroup G} :
    C.IsRelativelyConvex ↔
      ∃ (l : LinearOrder (G ⧸ C)), ∀ g : G, @StrictMono (G ⧸ C) (G ⧸ C) l.toPreorder l.toPreorder
        (fun q : G ⧸ C ↦ g • q) := by
  rw [isRelativelyConvex_iff_exists_smulMono_quotient, and_iff_right (hG.subgroup C)]

end ConvexSubgroups

end Subgroup

namespace Group.LeftPositiveCone

section ReplaceConvex

variable {G : Type*} [Group G]

/-- **Lexicographic cone replacement**: given a left-positive cone `P` on `G`, a `P`-convex
subgroup `C`, and any left-positive cone `Q` on `C`, `P.replaceConvex hC Q` is the left-positive
cone agreeing with `P` outside `C` and with `Q` inside `C`. -/
@[expose] def replaceConvex (P : LeftPositiveCone G) {C : Subgroup G} (hC : C.IsConvexFor P)
    (Q : LeftPositiveCone C) : LeftPositiveCone G where
  carrier := {g : G | (g ∈ P ∧ g ∉ C) ∨ ∃ hc : g ∈ C, ⟨g, hc⟩ ∈ Q}
  mul_mem' {a b} ha hb := by
    let _ := P.toLinearOrder
    rcases ha with ⟨haP, haC⟩ | ⟨haC, haQ⟩ <;> rcases hb with ⟨hbP, hbC⟩ | ⟨hbC, hbQ⟩
    · refine Or.inl ⟨P.mul_mem haP hbP, fun habC ↦ haC ?_⟩
      exact Subgroup.isConvexFor_iff_pos_interval.mp hC a haP (a * b) habC
        ((P.toLinearOrder_lt_iff a (a * b)).mpr (by simpa using hbP))
    · refine Or.inl ⟨Subgroup.mul_mem_of_notMem hC haP haC hbC,
        fun habC ↦ haC (by simpa using C.mul_mem habC (C.inv_mem hbC))⟩
    · refine Or.inl ⟨?_, fun habC ↦ hbC (by simpa using C.mul_mem (C.inv_mem haC) habC)⟩
      by_contra hnot
      have hab1 : a * b ≠ 1 := fun h1 ↦ hbC (eq_inv_of_mul_eq_one_right h1 ▸ C.inv_mem haC)
      have hinvP : (a * b)⁻¹ ∈ P :=
        (P.trichotomy (a * b)).elim (fun h ↦ (hab1 h).elim) (·.resolve_left hnot)
      exact hbC (Subgroup.isConvexFor_iff_pos_interval.mp hC b hbP a⁻¹ (C.inv_mem haC)
        ((P.toLinearOrder_lt_iff b a⁻¹).mpr (by rwa [← mul_inv_rev])))
    · exact Or.inr ⟨C.mul_mem haC hbC, Q.mul_mem haQ hbQ⟩
  one_notMem' := by rintro (⟨h1, _⟩ | ⟨_, hQ⟩); exacts [P.one_notMem h1, Q.one_notMem hQ]
  trichotomy' g := by
    by_cases hgC : g ∈ C
    · exact (Q.trichotomy ⟨g, hgC⟩).elim (fun h1 ↦ Or.inl (congrArg Subtype.val h1))
        (·.elim (fun hpos ↦ Or.inr (Or.inl (Or.inr ⟨hgC, hpos⟩)))
          (fun hneg ↦ Or.inr (Or.inr (Or.inr ⟨C.inv_mem hgC, hneg⟩))))
    · exact (P.trichotomy g).elim (fun h1 ↦ (hgC (h1 ▸ C.one_mem)).elim)
        (·.elim (fun hpos ↦ Or.inr (Or.inl (Or.inl ⟨hpos, hgC⟩)))
          (fun hneg ↦ Or.inr (Or.inr (Or.inl ⟨hneg, fun h ↦ hgC (by simpa using C.inv_mem h)⟩))))

/-- Definitional unfolding of `LeftPositiveCone.replaceConvex`. -/
theorem replaceConvex_def (P : LeftPositiveCone G) {C : Subgroup G} (hC : C.IsConvexFor P)
    (Q : LeftPositiveCone C) :
    (P.replaceConvex hC Q : Set G) = {g : G | (g ∈ P ∧ g ∉ C) ∨ ∃ hc : g ∈ C, ⟨g, hc⟩ ∈ Q} := rfl

@[simp, grind =]
theorem mem_replaceConvex_iff {P : LeftPositiveCone G} {C : Subgroup G} (hC : C.IsConvexFor P)
    {Q : LeftPositiveCone C} {g : G} :
    g ∈ P.replaceConvex hC Q ↔ (g ∈ P ∧ g ∉ C) ∨ ∃ hc : g ∈ C, ⟨g, hc⟩ ∈ Q := Iff.rfl

@[simp, grind =]
theorem replaceConvex_restrict_self (P : LeftPositiveCone G) {C : Subgroup G}
    (hC : C.IsConvexFor P) : P.replaceConvex hC (P.restrict C) = P :=
  SetLike.ext fun g ↦ by
    simp only [mem_replaceConvex_iff, mem_restrict_iff]; by_cases h : g ∈ C <;> simp [h]

@[simp, grind =]
theorem replaceConvex_restrict (P : LeftPositiveCone G) {C : Subgroup G} (hC : C.IsConvexFor P)
    (Q : LeftPositiveCone C) : (P.replaceConvex hC Q).restrict C = Q := SetLike.ext fun _ ↦ by simp

/-- The subgroup `C` remains convex for the replaced cone `P.replaceConvex hC Q`. -/
theorem isConvexFor_replaceConvex (P : LeftPositiveCone G) {C : Subgroup G} (hC : C.IsConvexFor P)
    (Q : LeftPositiveCone C) : C.IsConvexFor (P.replaceConvex hC Q) := by
  rw [Subgroup.isConvexFor_iff_pos_interval]
  intro x hx y hy hxy
  rcases hx with ⟨hxP, hxC⟩ | ⟨hxC, _⟩
  · exfalso
    rcases (toLinearOrder_lt_iff _ x y).mp hxy with ⟨hxyP, _⟩ | ⟨hxyC, _⟩
    · exact hxC (Subgroup.isConvexFor_iff_pos_interval.mp hC x hxP y hy
        ((P.toLinearOrder_lt_iff x y).mpr hxyP))
    · exact hxC (by simpa using C.inv_mem (C.mul_mem hxyC (C.inv_mem hy)))
  · exact hxC

/-- The replacement map `Q ↦ P.replaceConvex hC Q` is injective. -/
theorem replaceConvex_injective (P : LeftPositiveCone G) {C : Subgroup G} (hC : C.IsConvexFor P) :
    Function.Injective (P.replaceConvex hC) := fun Q₁ Q₂ h ↦ by
  rw [← replaceConvex_restrict P hC Q₁, ← replaceConvex_restrict P hC Q₂, h]

/-- The replacement map `Q ↦ P.replaceConvex hC Q` is continuous. -/
@[fun_prop]
theorem continuous_replaceConvex (P : LeftPositiveCone G) {C : Subgroup G} (hC : C.IsConvexFor P) :
    Continuous (P.replaceConvex hC) :=
  continuous_toBoolFun_eval (P.replaceConvex hC) fun g ↦ by
    by_cases hgC : g ∈ C
    · rw [toBoolFun_comp_eq_of_iff (P.replaceConvex hC) g ⟨g, hgC⟩ fun Q ↦ by simp [hgC]]
      exact (continuous_apply (⟨g, hgC⟩ : C)).comp continuous_toBoolFun
    · have heq : (fun Q : LeftPositiveCone C ↦ (P.replaceConvex hC Q).toBoolFun g) =
          fun _ ↦ P.toBoolFun g := by
        funext Q
        by_cases hP : g ∈ P
        · rw [(toBoolFun_eq_true_iff _ g).mpr (Or.inl ⟨hP, hgC⟩),
            (toBoolFun_eq_true_iff P g).mpr hP]
        · rw [(toBoolFun_eq_false_iff _ g).mpr (by simp [hgC, hP]),
            (toBoolFun_eq_false_iff P g).mpr hP]
      rw [heq]; exact continuous_const

@[simp, grind =]
theorem replaceConvex_smul_eq (P : LeftPositiveCone G) {C : Subgroup G} (hC : C.IsConvexFor P)
    (Q : LeftPositiveCone C) (c : C) :
    (c : G) • P.replaceConvex hC Q = P.replaceConvex hC (c • Q) := by
  refine SetLike.ext fun g ↦ ?_
  simp only [mem_smul_iff, mem_replaceConvex_iff]
  by_cases hgC : g ∈ C
  · have hconjC : (c : G)⁻¹ * g * c ∈ C := C.mul_mem (C.mul_mem (C.inv_mem c.2) hgC) c.2
    simp only [hconjC, hgC, not_true_eq_false, and_false, false_or, exists_true_left]; rfl
  · have hconj_notC : (c : G)⁻¹ * g * c ∉ C := fun hmem ↦ hgC (by
      have h := C.mul_mem (C.mul_mem c.2 hmem) (C.inv_mem c.2)
      rwa [(by group : (c : G) * ((c : G)⁻¹ * g * c) * (c : G)⁻¹ = g)] at h)
    simp only [hconj_notC, hgC, not_false_eq_true, and_true, IsEmpty.exists_iff, or_false]
    refine ⟨fun hconjP ↦ ?_, fun hgP ↦ hC.conj_mem_of_notMem c.2 hgP hgC⟩
    have hback := hC.conj_mem_of_notMem (C.inv_mem c.2) hconjP hconj_notC
    rwa [(by group : ((c : G)⁻¹)⁻¹ * ((c : G)⁻¹ * g * c) * (c : G)⁻¹ = g)] at hback

/-- **Convex condensation transfer**: if `C` is convex for `P` and `P.restrict C` is a limit point
of its punctured `C`-conjugacy orbit, then `P` is a limit point of its punctured `G`-conjugacy
orbit. -/
theorem clusterPt_orbit_of_isConvexFor {P : LeftPositiveCone G} {C : Subgroup G}
    (hC : C.IsConvexFor P)
    (hclus : ClusterPt (P.restrict C)
      (Filter.principal (MulAction.orbit C (P.restrict C) \ {P.restrict C}))) :
    ClusterPt P (Filter.principal (MulAction.orbit G P \ {P})) := by
  rw [clusterPt_principal_iff] at hclus ⊢
  intro U hU
  have hcont : ContinuousAt (P.replaceConvex hC) (P.restrict C) :=
    (continuous_replaceConvex P hC).continuousAt
  rw [ContinuousAt, replaceConvex_restrict_self] at hcont
  obtain ⟨Q, hQU, ⟨c, rfl⟩, hQne⟩ := hclus (P.replaceConvex hC ⁻¹' U) (hcont hU)
  refine ⟨(c : G) • P, ?_, ⟨(c : G), rfl⟩, fun heq ↦ hQne ?_⟩
  · have heq' : (c : G) • P = P.replaceConvex hC (c • P.restrict C) := by
      conv_lhs => rw [← replaceConvex_restrict_self P hC]
      exact replaceConvex_smul_eq P hC (P.restrict C) c
    exact heq' ▸ hQU
  · rw [Set.mem_singleton_iff]
    have h := congrArg (fun R : LeftPositiveCone G ↦ R.restrict C) heq
    rwa [restrict_smul] at h

end ReplaceConvex

/-! ### 5. Concrete witnesses on `Multiplicative ℤ` -/

section IntWitnesses

/-- The standard positive cone `{ofAdd k | 0 < k}` on `Multiplicative ℤ`. -/
@[expose] def intPos : LeftPositiveCone (Multiplicative ℤ) := ofLinearOrder (Multiplicative ℤ)

/-- The reversed positive cone `{ofAdd k | k < 0}` on `Multiplicative ℤ`. -/
@[expose] def intNeg : LeftPositiveCone (Multiplicative ℤ) := intPos.opposite

@[simp, grind =]
theorem mem_intPos_iff {x : Multiplicative ℤ} :
    x ∈ intPos ↔ (0 : ℤ) < Multiplicative.toAdd x := mem_ofLinearOrder_iff

@[simp, grind =]
theorem mem_intNeg_iff {x : Multiplicative ℤ} :
    x ∈ intNeg ↔ Multiplicative.toAdd x < 0 := by
  rw [intNeg, mem_opposite_iff, mem_intPos_iff]; simp

/-- `intPos` and `intNeg` are distinct left-positive cones on `Multiplicative ℤ`. -/
theorem intPos_ne_intNeg : intPos ≠ intNeg := fun h ↦ by
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ intPos := by simp
  rw [h, mem_intNeg_iff] at h1; simp at h1

private lemma pow_mem_of_mem {G : Type*} [Group G] {P : LeftPositiveCone G} {x : G} (hx : x ∈ P)
    {n : ℕ} (hn : n ≠ 0) : x ^ n ∈ P := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ k ih =>
    exact if hk : k = 0 then by simpa [hk] using hx else pow_succ x k ▸ P.mul_mem (ih hk) hx

private lemma eq_intPos_of_one_mem {P : LeftPositiveCone (Multiplicative ℤ)}
    (hpos : Multiplicative.ofAdd (1 : ℤ) ∈ P) : P = intPos := by
  refine SetLike.ext fun x ↦ ?_
  rcases Multiplicative.ofAdd.surjective x with ⟨k, rfl⟩
  simp only [mem_intPos_iff, toAdd_ofAdd]
  refine ⟨fun hxP ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases hle.lt_or_eq with hlt | rfl
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr hlt).le
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ n = (Multiplicative.ofAdd k)⁻¹ :=
        Multiplicative.toAdd.injective (by simp [← hn])
      exact P.inv_notMem hxP (hpow ▸ pow_mem_of_mem hpos (by omega))
    · exact P.one_notMem hxP
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd k :=
      Multiplicative.toAdd.injective (by simp [← hn])
    exact hpow ▸ pow_mem_of_mem hpos (by omega)

/-- Every left-positive cone on `Multiplicative ℤ` equals either `intPos` or `intNeg`. -/
theorem eq_intPos_or_intNeg (P : LeftPositiveCone (Multiplicative ℤ)) :
    P = intPos ∨ P = intNeg := by
  rcases P.trichotomy (Multiplicative.ofAdd (1 : ℤ)) with h1 | hpos | hneg
  · exact False.elim (one_ne_zero (Multiplicative.ofAdd.injective h1))
  · exact Or.inl (eq_intPos_of_one_mem hpos)
  · right
    have hneg' : P.opposite = intPos := eq_intPos_of_one_mem (mem_opposite_iff.mpr hneg)
    rw [← P.opposite_opposite, hneg']; rfl

/-- Concrete cardinality witness: `LeftPositiveCone (Multiplicative ℤ)` has exactly `2` elements.
-/
theorem card_multiplicative_int : Nat.card (LeftPositiveCone (Multiplicative ℤ)) = 2 := by
  let e : LeftPositiveCone (Multiplicative ℤ) ≃ Bool :=
    { toFun := fun P ↦ @decide (P = intPos) (Classical.propDecidable _)
      invFun := fun b ↦ if b then intPos else intNeg
      left_inv := fun P ↦ by
        rcases eq_intPos_or_intNeg P with rfl | rfl <;> simp [intPos_ne_intNeg.symm]
      right_inv := fun b ↦ by cases b <;> simp [intPos_ne_intNeg.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Concrete topology witness: every singleton in `LeftPositiveCone (Multiplicative ℤ)` is open
(both left-orderings of `Multiplicative ℤ` are isolated points). -/
theorem isOpen_singleton_multiplicative_int (P : LeftPositiveCone (Multiplicative ℤ)) :
    IsOpen ({P} : Set (LeftPositiveCone (Multiplicative ℤ))) := by
  rcases eq_intPos_or_intNeg P with rfl | rfl
  · convert isOpen_basicOpen (Multiplicative.ofAdd (1 : ℤ)) using 1
    ext Q; rcases eq_intPos_or_intNeg Q with rfl | rfl <;> simp [intPos_ne_intNeg.symm]
  · convert isOpen_basicOpen (Multiplicative.ofAdd (-1 : ℤ)) using 1
    ext Q; rcases eq_intPos_or_intNeg Q with rfl | rfl <;> simp [intPos_ne_intNeg]

end IntWitnesses

end Group.LeftPositiveCone

namespace Subgroup

/-- Concrete convex-subgroup witness: for any left-positive cone `P` on `Multiplicative ℤ`, the
only `P`-convex subgroups of `Multiplicative ℤ` are `⊥` and `⊤`. -/
theorem isConvexFor_multiplicative_int_iff (P : Group.LeftPositiveCone (Multiplicative ℤ))
    (C : Subgroup (Multiplicative ℤ)) : C.IsConvexFor P ↔ C = ⊥ ∨ C = ⊤ := by
  refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (· ▸ isConvexFor_bot P) (· ▸ isConvexFor_top P)⟩
  by_cases hbot : C = ⊥; · exact Or.inl hbot
  right; rw [Subgroup.eq_top_iff']
  obtain ⟨⟨x, hxC⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective x
  have hk0 : k ≠ 0 := fun h ↦ hx1 (Subtype.ext (by simp [h]))
  have habs_mem : Multiplicative.ofAdd |k| ∈ C := by
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · rw [abs_of_neg hlt]; simpa using C.inv_mem hxC
    · rw [abs_of_pos hgt]; exact hxC
  have h1_mem : Multiplicative.ofAdd (1 : ℤ) ∈ C := by
    rcases (Int.one_le_abs hk0).lt_or_eq with hlt | heq
    · rcases Group.LeftPositiveCone.eq_intPos_or_intNeg P with rfl | rfl
      · refine (isConvexFor_iff_pos_interval.mp hC) (Multiplicative.ofAdd 1) (by simp)
          (Multiplicative.ofAdd |k|) habs_mem
          ((Group.LeftPositiveCone.toLinearOrder_lt_iff _ _ _).mpr ?_)
        simp only [Group.LeftPositiveCone.mem_intPos_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]; omega
      · have hneg : Multiplicative.ofAdd (-|k|) ∈ C := by simpa using C.inv_mem habs_mem
        have hneg1 : Multiplicative.ofAdd (-1 : ℤ) ∈ C := by
          refine (isConvexFor_iff_pos_interval.mp hC) (Multiplicative.ofAdd (-1)) (by simp)
            (Multiplicative.ofAdd (-|k|)) hneg
            ((Group.LeftPositiveCone.toLinearOrder_lt_iff _ _ _).mpr ?_)
          simp only [Group.LeftPositiveCone.mem_intNeg_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]
          omega
        simpa using C.inv_mem hneg1
    · rwa [← heq] at habs_mem
  intro y; obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective y
  have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ m = Multiplicative.ofAdd m :=
    Multiplicative.toAdd.injective (by simp)
  exact hpow ▸ C.zpow_mem h1_mem m

end Subgroup
