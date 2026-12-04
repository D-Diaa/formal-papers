module

public import PaperLib.Topology.Surface.EulerGenus
public import PaperLib.Topology.SurfaceMappingClass.DiskPolygon
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface
public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk
public import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
public import PaperLib.Topology.SurfaceMappingClass.RegularPolygonEquiv
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

/-!
# Bridge Between `TopologicalSpace.HyperbolicSurface` and `TauCeti.UpperHalfPlane.HyperbolicSurface`

Constructs an explicit homeomorphism between the two canonical genus-$g$ ($g \ge 2$) closed
hyperbolic surface models:

- `TopologicalSpace.HyperbolicSurface g hg` (used by `CellularComplex`, `PantsGeodesic`, and
  `TwistCollar`), and
- `TauCeti.UpperHalfPlane.HyperbolicSurface hg` (used by `HyperbolicRealization`, carrying a
  canonical complex `1`-manifold atlas, homological orientation, finite CW type, Euler
  characteristic $2 - 2g$, and surface genus $g$).

Both models are canonically homeomorphic to the commutator $4g$-gon quotient of the closed unit
disc (`DiskPolyQuotient (4 * g) (commPair g)` and `PolygonQuotient (orientableWord g)`), whose
generating boundary relations coincide identically.

## Main declarations

- `TopologicalSpace.diskPolyQuotientCommEquivPolygonQuotient`
- `TopologicalSpace.hyperbolicSurfaceEquivRealization`
- `TopologicalSpace.exists_chartedSpace_homologicalOrientation_hyperbolicSurface`
-/

@[expose] public section

noncomputable section

open Complex Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

theorem orientableWord_getElem_aux (g : ℕ) (k : Fin (4 * g)) :
    (Homeomorph.MappingClassGroup.orientableWord g)[k.val]'(by
      rw [Homeomorph.MappingClassGroup.orientableWord_length]; exact k.2) =
      if k.val % 4 = 0 then (2 * (k.val / 4), true)
      else if k.val % 4 = 1 then (2 * (k.val / 4) + 1, true)
      else if k.val % 4 = 2 then (2 * (k.val / 4), false)
      else (2 * (k.val / 4) + 1, false) := by
  have hlen : ∀ m : ℕ, ((List.range m).flatMap fun i ↦
      [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]).length = 4 * m := by
    intro m
    simp [List.length_flatMap, List.map_const', mul_comm]
  have hget {l₁ l₂ : List (ℕ × Bool)} (h : l₁ = l₂) (i : ℕ) (hi₁ : i < l₁.length) :
      l₁[i]'hi₁ = l₂[i]'(h ▸ hi₁) := by
    subst h; rfl
  have haux : ∀ (m : ℕ) (j : Fin (4 * m)),
      ((List.range m).flatMap fun i ↦
        [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)])[j.val]'(by
          rw [hlen m]; exact j.2) =
        if j.val % 4 = 0 then (2 * (j.val / 4), true)
        else if j.val % 4 = 1 then (2 * (j.val / 4) + 1, true)
        else if j.val % 4 = 2 then (2 * (j.val / 4), false)
        else (2 * (j.val / 4) + 1, false) := by
    intro m
    induction m with
    | zero => intro j; exact Fin.elim0 j
    | succ m ih =>
      intro j
      have hflat : ((List.range (m + 1)).flatMap fun i ↦
          [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) =
          ((List.range m).flatMap fun i ↦
            [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) ++
          [(2 * m, true), (2 * m + 1, true), (2 * m, false), (2 * m + 1, false)] := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine (hget hflat j.val (by rw [hlen (m + 1)]; exact j.2)).trans ?_
      by_cases hlt : j.val < 4 * m
      · rw [List.getElem_append_left (by rw [hlen m]; exact hlt)]
        exact ih ⟨j.val, hlt⟩
      · rw [List.getElem_append_right (by rw [hlen m]; omega)]
        simp only [hlen m]
        have hq : j.val / 4 = m := by omega
        have hmod : j.val - 4 * m = 0 ∨ j.val - 4 * m = 1 ∨
            j.val - 4 * m = 2 ∨ j.val - 4 * m = 3 := by omega
        rcases hmod with h | h | h | h <;>
          simp [h, hq, show j.val % 4 = j.val - 4 * m by omega]
  exact (hget (Homeomorph.MappingClassGroup.orientableWord_def g) k.val
    (by rw [Homeomorph.MappingClassGroup.orientableWord_length]; exact k.2)).trans (haux g k)

theorem polygonArc_eq_diskArc (n : ℕ) (k : Fin n) (t : I) :
    (Homeomorph.MappingClassGroup.polygonArc n k t : ℂ) = diskArc n k t := by
  rw [Homeomorph.MappingClassGroup.polygonArc_val, diskArc_def]
  simp only [Complex.ofReal_natCast]

/-- Explicit identity-lifted homeomorphism between `DiskPolyQuotient (4 * g) (commPair g)` and
`Homeomorph.MappingClassGroup.PolygonQuotient (Homeomorph.MappingClassGroup.orientableWord g)`. -/
def diskPolyQuotientCommEquivPolygonQuotient (g : ℕ) :
    DiskPolyQuotient (4 * g) (commPair g) ≃ₜ
      Homeomorph.MappingClassGroup.PolygonQuotient
        (Homeomorph.MappingClassGroup.orientableWord g) := by
  set w := Homeomorph.MappingClassGroup.orientableWord g
  have hwlen : w.length = 4 * g := Homeomorph.MappingClassGroup.orientableWord_length g
  have hrel_iff : ∀ x y : closedBall (0 : ℂ) 1,
      diskPolyRel (4 * g) (commPair g) x y ↔ Homeomorph.MappingClassGroup.polygonRel w x y := by
    intro x y
    rw [diskPolyRel_iff, Homeomorph.MappingClassGroup.polygonRel_def]
    constructor
    · rintro ⟨i, t, hx, hy⟩
      let k₁ : Fin w.length := i.cast hwlen.symm
      let k₂ : Fin w.length := (commPair g i).cast hwlen.symm
      have hne : k₁ ≠ k₂ := fun h ↦
        commPair_ne_self g i (Fin.ext (by simpa [k₁, k₂] using (congrArg Fin.val h).symm))
      have he1 := orientableWord_getElem_aux g i
      have he2 := orientableWord_getElem_aux g (commPair g i)
      have hpair : w[k₁.1].1 = w[k₂.1].1 ∧ w[k₁.1].2 ≠ w[k₂.1].2 := by
        have hv1 : w[k₁.1] = w[i.val]'(by rw [hwlen]; exact i.2) := rfl
        have hv2 : w[k₂.1] = w[(commPair g i).val]'(by rw [hwlen]; exact (commPair g i).2) := rfl
        rw [hv1, hv2, he1, he2]
        have hcv : (commPair g i).val = if i.val % 4 < 2 then i.val + 2 else i.val - 2 :=
          commPair_val g i
        have hm : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
        rcases hm with h | h | h | h
        · have hc : (commPair g i).val = i.val + 2 := by rw [hcv, ite_eq_left (by omega)]
          have hq : (commPair g i).val / 4 = i.val / 4 := by rw [hc]; omega
          have hr : (commPair g i).val % 4 = 2 := by rw [hc]; omega
          simp only [h, hq, hr, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, and_self,
            ne_eq, Bool.true_eq_false, not_false_eq_true]
        · have hc : (commPair g i).val = i.val + 2 := by rw [hcv, ite_eq_left (by omega)]
          have hq : (commPair g i).val / 4 = i.val / 4 := by rw [hc]; omega
          have hr : (commPair g i).val % 4 = 3 := by rw [hc]; omega
          simp only [h, hq, hr, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.one_ne_zero,
            show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, and_self, ne_eq,
            Bool.true_eq_false, not_false_eq_true]
        · have hc : (commPair g i).val = i.val - 2 := by rw [hcv, ite_eq_right (by omega)]
          have hq : (commPair g i).val / 4 = i.val / 4 := by rw [hc]; omega
          have hr : (commPair g i).val % 4 = 0 := by rw [hc]; omega
          simp only [h, hq, hr, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, and_self,
            ne_eq, Bool.false_eq_true, not_false_eq_true]
        · have hc : (commPair g i).val = i.val - 2 := by rw [hcv, ite_eq_right (by omega)]
          have hq : (commPair g i).val / 4 = i.val / 4 := by rw [hc]; omega
          have hr : (commPair g i).val % 4 = 1 := by rw [hc]; omega
          simp only [h, hq, hr, ↓reduceIte, show (3 : ℕ) ≠ 0 by omega,
            show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, Nat.one_ne_zero, and_self,
            ne_eq, Bool.false_eq_true, not_false_eq_true]
      have hflip : Homeomorph.MappingClassGroup.flipUnit t = σ t :=
        Subtype.ext (Homeomorph.MappingClassGroup.flipUnit_val t)
      refine ⟨k₁, k₂, t, hne, hpair.1, ?_, ?_⟩
      · apply Subtype.ext
        rw [Homeomorph.MappingClassGroup.polygonArc_cast hwlen,
          show k₁.cast hwlen = i from Fin.ext rfl, polygonArc_eq_diskArc]
        exact hx
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hpair.2, hflip]
        apply Subtype.ext
        rw [Homeomorph.MappingClassGroup.polygonArc_cast hwlen,
          show k₂.cast hwlen = commPair g i from Fin.ext rfl, polygonArc_eq_diskArc]
        exact hy
    · rintro ⟨k₁, k₂, t, hne, hlab, hx, hy⟩
      let i₁ : Fin (4 * g) := k₁.cast hwlen
      let i₂ : Fin (4 * g) := k₂.cast hwlen
      have hi_ne : i₁ ≠ i₂ := fun h ↦
        hne (Fin.ext (by simpa [i₁, i₂] using congrArg Fin.val h))
      have he1 := orientableWord_getElem_aux g i₁
      have he2 := orientableWord_getElem_aux g i₂
      have hpair : i₂ = commPair g i₁ ∧ w[k₁.1].2 ≠ w[k₂.1].2 := by
        have hv1 : w[k₁.1] = w[i₁.val]'(by rw [hwlen]; exact i₁.2) := rfl
        have hv2 : w[k₂.1] = w[i₂.val]'(by rw [hwlen]; exact i₂.2) := rfl
        rw [hv1, hv2, he1, he2] at hlab ⊢
        have hm1 : i₁.val % 4 = 0 ∨ i₁.val % 4 = 1 ∨ i₁.val % 4 = 2 ∨ i₁.val % 4 = 3 := by omega
        have hm2 : i₂.val % 4 = 0 ∨ i₂.val % 4 = 1 ∨ i₂.val % 4 = 2 ∨ i₂.val % 4 = 3 := by omega
        have hdiv : i₁.val / 4 = i₂.val / 4 →
            i₁.val - i₁.val % 4 = i₂.val - i₂.val % 4 := fun h ↦ by omega
        rcases hm1 with h1 | h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 | h2 <;>
          simp only [h1, h2, ↓reduceIte, Nat.one_ne_zero,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega] at hlab ⊢
        all_goals
          first
          | omega
          | (have hq : i₁.val - i₁.val % 4 = i₂.val - i₂.val % 4 := hdiv (by omega)
             refine ⟨Fin.ext ?_, by decide⟩
             rw [commPair_val]
             first
             | (rw [ite_eq_left (by omega)]; omega)
             | (rw [ite_eq_right (by omega)]; omega))
      have hflip : Homeomorph.MappingClassGroup.flipUnit t = σ t :=
        Subtype.ext (Homeomorph.MappingClassGroup.flipUnit_val t)
      refine ⟨i₁, t, ?_, ?_⟩
      · rw [hx, Homeomorph.MappingClassGroup.polygonArc_cast hwlen, polygonArc_eq_diskArc]
      · rw [hy, ite_eq_right_iff.2 fun h ↦ absurd h hpair.2, hflip,
          Homeomorph.MappingClassGroup.polygonArc_cast hwlen, polygonArc_eq_diskArc, ← hpair.1]
  refine Homeomorph.MappingClassGroup.homeomorphOfQuotientMaps
    (q₁ := (Quotient.mk (diskPolySetoid (4 * g) (commPair g)) :
      closedBall (0 : ℂ) 1 → DiskPolyQuotient (4 * g) (commPair g)))
    (q₂ := Homeomorph.MappingClassGroup.polygonQuotientMk w)
    isQuotientMap_quotient_mk'
    (Homeomorph.MappingClassGroup.isQuotientMap_polygonQuotientMk w) fun x y ↦ ?_
  have hlhs : ((Quotient.mk (diskPolySetoid (4 * g) (commPair g)) x :
        DiskPolyQuotient (4 * g) (commPair g)) =
      (Quotient.mk (diskPolySetoid (4 * g) (commPair g)) y :
        DiskPolyQuotient (4 * g) (commPair g))) ↔
      Relation.EqvGen (diskPolyRel (4 * g) (commPair g)) x y :=
    Quotient.eq.trans (by rw [diskPolySetoid_r])
  have heqv : Relation.EqvGen (diskPolyRel (4 * g) (commPair g)) x y ↔
      Relation.EqvGen (Homeomorph.MappingClassGroup.polygonRel w) x y :=
    Homeomorph.MappingClassGroup.eqvGen_map_iff (Equiv.refl _)
      (fun a b hab ↦ (hrel_iff a b).mp hab) (fun a b hab ↦ (hrel_iff a b).mpr hab) x y
  exact hlhs.trans (heqv.trans
    (Homeomorph.MappingClassGroup.polygonQuotientMk_eq_iff w x y).symm)

/-- Canonical homeomorphism between `TopologicalSpace.HyperbolicSurface g hg` and
`TauCeti.UpperHalfPlane.HyperbolicSurface hg` (`2 ≤ g`), factoring through the shared commutator
$4g$-gon quotient of the closed unit disc. -/
def hyperbolicSurfaceEquivRealization (g : ℕ) (hg : 2 ≤ g) :
    HyperbolicSurface g hg ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg :=
  let _ : NeZero g := ⟨by omega⟩
  ((commPolygonQuotientHomeomorphHyperbolicSurface g hg).symm.trans
    (diskPolyQuotientCommEquiv g).symm).trans
    ((diskPolyQuotientCommEquivPolygonQuotient g).trans
      (TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg))

/-- `HyperbolicSurface g hg` has finite CW type. -/
theorem finiteCWType_hyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    TauCeti.FiniteCWType (HyperbolicSurface g hg) :=
  (hyperbolicSurfaceEquivRealization g hg).finiteCWType

/-- The Euler characteristic of `HyperbolicSurface g hg` is `2 - 2g`. -/
theorem eulerChar_hyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    let _ : TauCeti.FiniteCWType (HyperbolicSurface g hg) := finiteCWType_hyperbolicSurface g hg
    TauCeti.eulerChar (HyperbolicSurface g hg) = 2 - 2 * (g : ℤ) :=
  let _ : TauCeti.FiniteCWType (HyperbolicSurface g hg) := finiteCWType_hyperbolicSurface g hg
  (hyperbolicSurfaceEquivRealization g hg).eulerChar_eq.trans
    (TauCeti.UpperHalfPlane.eulerChar_hyperbolicSurface hg)

/-- The rational homological genus of `HyperbolicSurface g hg` is `g`. -/
theorem surfaceGenus_hyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    TauCeti.surfaceGenus (HyperbolicSurface g hg) = g :=
  (hyperbolicSurfaceEquivRealization g hg).surfaceGenus_eq.trans
    (TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg)

/-- Every closed hyperbolic surface `HyperbolicSurface g hg` (`2 ≤ g`) carries a complex
`1`-manifold charted-space structure, a homological orientation, finite CW type, Euler
characteristic `2 - 2g`, and rational homological genus `g`. -/
theorem exists_chartedSpace_homologicalOrientation_hyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    ∃ (_ : ChartedSpace ℂ (HyperbolicSurface g hg))
      (_ : TauCeti.FiniteCWType (HyperbolicSurface g hg)),
      Nonempty (TauCeti.HomologicalOrientation (HyperbolicSurface g hg) ℂ 2) ∧
      TauCeti.eulerChar (HyperbolicSurface g hg) = 2 - 2 * (g : ℤ) ∧
      TauCeti.surfaceGenus (HyperbolicSurface g hg) = g := by
  let e := hyperbolicSurfaceEquivRealization g hg
  let _ : ChartedSpace ℂ (HyperbolicSurface g hg) := e.symm.chartedSpace
  let _ : TauCeti.FiniteCWType (HyperbolicSurface g hg) := e.finiteCWType
  obtain ⟨o⟩ := TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface hg
  refine ⟨inferInstance, inferInstance, ⟨o.comap e.isOpenEmbedding⟩, ?_, ?_⟩
  · exact e.eulerChar_eq.trans (TauCeti.UpperHalfPlane.eulerChar_hyperbolicSurface hg)
  · exact e.surfaceGenus_eq.trans (TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg)

end TopologicalSpace
