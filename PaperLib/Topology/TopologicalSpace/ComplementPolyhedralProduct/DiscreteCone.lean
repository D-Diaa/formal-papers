module

public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import PaperLib.Topology.ComplementPolyhedralProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Piecewise
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Discrete Cones, Pair Homotopies, and Cube Boundary Spheres

This module defines the discrete cone `PaperLib.TopologicalSpace.DiscreteCone Λ` over an arbitrary
index type `Λ` as the quotient of `Λ × unitInterval` collapsing `Λ × {0}` to a single apex,
equipped with the quotient topology induced by the discrete topology on `Λ`.

## Main Definitions and Results

* `PaperLib.TopologicalSpace.DiscreteCone`: the discrete cone carrier, with constructors `mk`,
  `apex`, `base`, subspace `baseSet`, radius map `radius`, radial contraction `scale`, and ray
  extractor `rayOfRadiusPos`.
* `PaperLib.TopologicalSpace.DiscreteCone.isOpen_iff`, `continuous_iff`, `continuous_lift`, and
  `continuous_prod_lift`: raywise continuity criteria on `DiscreteCone Λ` and on products
  `A × DiscreteCone Λ` with a locally compact factor `A`.
* `PaperLib.TopologicalSpace.DiscreteCone.instT2Space`, `instContractibleSpace`,
  `contractibleSpace_radius_lt_one`, `rayHomeomorphIoc`, and `radiusPosHomeomorph`: separation,
  contractibility, and punctured-cone product structure.
* `PaperLib.TopologicalSpace.DiscreteCone.finite_rays_of_isCompact`: every compact subset of
  `DiscreteCone Λ` meets only finitely many positive rays.
* `PaperLib.TopologicalSpace.DiscreteCone.map`, `homeomorphOfEquiv`, `finTwoHomeomorphIcc`, and
  `exists_pairRetract_icc_of_nontrivial`: functoriality, identification of `DiscreteCone (Fin 2)`
  with `([-1, 1], {-1, 1})`, and pair retracts for nontrivial `Λ`.
* `PaperLib.TopologicalSpace.DiscreteCone.exists_pairHomotopy_id`: any self-map of `DiscreteCone Λ`
  fixing every base point is homotopic to the identity through maps preserving `baseSet Λ`.
* `polyhedralProductUnitIntervalBoundaryPreSimplexBoundaryHomeomorphSphere` and
  `polyhedralProductUnitIntervalBoundarySimplexBoundaryHomeomorphSphere` (in
  `PaperLib.TopologicalSpace`): homeomorphism between the polyhedral product of
  `([-1, 1], {-1, 1})` over the simplex boundary and the Euclidean unit sphere.
-/

open TopologicalSpace
open scoped unitInterval

public section

namespace PaperLib.TopologicalSpace

universe u v w

/-! ### Carrier and quotient topology -/

/-- The equivalence relation on `Λ × unitInterval` collapsing `Λ × {0}` to a single apex while
keeping all points of positive radius distinct. -/
def DiscreteCone.setoid (Λ : Type u) : Setoid (Λ × I) where
  r p q := (p.2 = 0 ∧ q.2 = 0) ∨ (p.1 = q.1 ∧ p.2 = q.2)
  iseqv :=
    { refl := fun _ ↦ Or.inr ⟨rfl, rfl⟩
      symm := fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)
      trans := by
        rintro ⟨a, t⟩ ⟨b, s⟩ ⟨c, r⟩ (⟨ht, hs⟩ | ⟨rfl, rfl⟩) (⟨hs', hr⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨ht, hr⟩
        · exact Or.inl ⟨ht, hs⟩
        · exact Or.inl ⟨hs', hr⟩
        · exact Or.inr ⟨rfl, rfl⟩ }

/-- Characterization of the equivalence relation defining `DiscreteCone Λ`. -/
@[simp, grind =]
theorem DiscreteCone.setoid_r_iff {Λ : Type u} {p q : Λ × I} :
    (DiscreteCone.setoid Λ).r p q ↔ (p.2 = 0 ∧ q.2 = 0) ∨ (p.1 = q.1 ∧ p.2 = q.2) := by
  exact Iff.rfl

/-- The discrete cone over an index type `Λ`, formed by collapsing `Λ × {0}` in `Λ × [0, 1]`
to a single apex point. -/
@[expose] def DiscreteCone (Λ : Type u) : Type u :=
  Quotient (DiscreteCone.setoid Λ)

/-- Definitional unfolding of `TopologicalSpace.DiscreteCone`. -/
theorem discreteCone_def (Λ : Type u) :
    DiscreteCone Λ = Quotient (DiscreteCone.setoid Λ) := by rfl

/-- The quotient topology on `DiscreteCone Λ` induced from `Λ × [0, 1]` with the discrete
topology on `Λ`. -/
instance instTopologicalSpaceDiscreteCone (Λ : Type u) :
    TopologicalSpace (DiscreteCone Λ) :=
  let _ : TopologicalSpace Λ := ⊥
  instTopologicalSpaceQuotient (s := DiscreteCone.setoid Λ)

namespace DiscreteCone

variable {Λ : Type u}

/-- Canonical quotient constructor `mk a t` representing radius `t` along ray `a`. -/
def mk (a : Λ) (t : I) : DiscreteCone Λ :=
  Quotient.mk (DiscreteCone.setoid Λ) (a, t)

/-- Definitional unfolding of `DiscreteCone.mk`. -/
theorem mk_def (a : Λ) (t : I) :
    mk a t = Quotient.mk (DiscreteCone.setoid Λ) (a, t) := by rfl

/-- Induction principle on `DiscreteCone Λ`. -/
@[elab_as_elim]
theorem ind {p : DiscreteCone Λ → Prop} (h : ∀ (a : Λ) (t : I), p (mk a t))
    (w : DiscreteCone Λ) : p w :=
  Quotient.ind (fun q ↦ h q.1 q.2) w

/-- Equality criterion for points of `DiscreteCone Λ`. -/
@[simp, grind =]
theorem mk_eq_iff {a b : Λ} {t s : I} :
    mk a t = mk b s ↔ (t = 0 ∧ s = 0) ∨ (a = b ∧ t = s) :=
  Quotient.eq (r := DiscreteCone.setoid Λ)

/-- All rays meet at radius `0`. -/
theorem mk_zero_eq (a b : Λ) : mk a 0 = mk b 0 :=
  mk_eq_iff.mpr (Or.inl ⟨rfl, rfl⟩)

/-- The unique apex of `DiscreteCone Λ` when `Λ` is nonempty. -/
noncomputable def apex [Nonempty Λ] : DiscreteCone Λ :=
  mk (Classical.arbitrary Λ) 0

/-- Definitional unfolding of `DiscreteCone.apex`. -/
theorem apex_def [Nonempty Λ] :
    (apex : DiscreteCone Λ) = mk (Classical.arbitrary Λ) 0 := by rfl

/-- Every ray starts at `apex` at radius `0`. -/
@[simp, grind =]
theorem mk_zero [Nonempty Λ] (a : Λ) : mk a 0 = apex :=
  mk_zero_eq a (Classical.arbitrary Λ)

/-- The base endpoint of ray `a` at radius `1`. -/
def base (a : Λ) : DiscreteCone Λ := mk a 1

/-- Definitional unfolding of `DiscreteCone.base`. -/
theorem base_def (a : Λ) : base a = mk a 1 := by rfl

/-- The set of base endpoints `{base a | a : Λ}` of `DiscreteCone Λ`. -/
def baseSet (Λ : Type u) : Set (DiscreteCone Λ) := Set.range base

/-- Definitional unfolding of `DiscreteCone.baseSet`. -/
theorem baseSet_def (Λ : Type u) : baseSet Λ = Set.range base := by rfl

/-- The base-endpoint map `base : Λ → DiscreteCone Λ` is injective. -/
theorem base_injective : Function.Injective (base (Λ := Λ)) := by
  intro a b h
  rcases mk_eq_iff.mp h with ⟨h0, _⟩ | ⟨hab, _⟩
  · exact absurd h0 one_ne_zero
  · exact hab

/-- The canonical quotient projection `(a, t) ↦ mk a t` is a quotient map when `Λ` carries the
discrete topology. -/
theorem isQuotientMap_mk :
    let _ : TopologicalSpace Λ := ⊥
    Topology.IsQuotientMap (fun p : Λ × I ↦ mk p.1 p.2) := by
  let _ : TopologicalSpace Λ := ⊥
  exact ⟨⟨rfl⟩, Quotient.mk_surjective⟩

/-- A subset of `DiscreteCone Λ` is open if and only if its preimage along every ray is open in
the unit interval. -/
theorem isOpen_iff {s : Set (DiscreteCone Λ)} :
    IsOpen s ↔ ∀ a : Λ, IsOpen {t : I | mk a t ∈ s} := by
  let _ : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  rw [← isQuotientMap_mk.isOpen_preimage]
  constructor
  · intro hs a
    exact hs.preimage (continuous_const.prodMk continuous_id)
  · intro hs
    have hEq : (fun p : Λ × I ↦ mk p.1 p.2) ⁻¹' s =
        ⋃ a : Λ, ({a} : Set Λ) ×ˢ {t : I | mk a t ∈ s} := by
      ext ⟨a, t⟩; simp
    rw [hEq]
    exact isOpen_iUnion fun a ↦ (isOpen_discrete _).prod (hs a)

/-- Each ray inclusion `t ↦ mk a t` is continuous. -/
theorem continuous_mk (a : Λ) : Continuous (mk a) := by
  rw [continuous_def]
  exact fun _ hs ↦ isOpen_iff.mp hs a

/-- A function out of `DiscreteCone Λ` is continuous if and only if its restriction to every ray
is continuous. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : DiscreteCone Λ → Y} :
    Continuous f ↔ ∀ a : Λ, Continuous (fun t : I ↦ f (mk a t)) := by
  simp only [continuous_def]
  exact ⟨fun hf a U hU ↦ isOpen_iff.mp (hf U hU) a,
    fun hf U hU ↦ isOpen_iff.mpr fun a ↦ hf a U hU⟩

/-- Raywise continuity criterion for maps out of `DiscreteCone Λ`. -/
theorem continuous_lift {Y : Type*} [TopologicalSpace Y] {f : DiscreteCone Λ → Y}
    (hf : ∀ a : Λ, Continuous (fun t : I ↦ f (mk a t))) : Continuous f :=
  continuous_iff.mpr hf

/-- Raywise continuity criterion for maps out of `A × DiscreteCone Λ` when `A` is locally
compact. -/
theorem continuous_prod_lift {A Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace Y] {F : A × DiscreteCone Λ → Y}
    (hF : ∀ a : Λ, Continuous (fun p : A × I ↦ F (p.1, mk a p.2))) : Continuous F := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hxy
  obtain ⟨a₀, t₀, rfl⟩ : ∃ a₀ t₀, y₀ = mk a₀ t₀ := ind (fun a t ↦ ⟨a, t, rfl⟩) y₀
  have hslice : IsOpen {x : A | F (x, mk a₀ t₀) ∈ U} :=
    hU.preimage ((hF a₀).comp (continuous_id.prodMk continuous_const))
  obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ :=
    LocallyCompactSpace.local_compact_nhds x₀ _ (hslice.mem_nhds hxy)
  let V : Set (DiscreteCone Λ) := {y | ∀ x ∈ K, F (x, y) ∈ U}
  have hV_open : IsOpen V := by
    rw [isOpen_iff]
    intro a
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hWa : IsOpen {p : A × I | F (p.1, mk a p.2) ∈ U} := hU.preimage (hF a)
    have hKV : K ×ˢ ({t} : Set I) ⊆ {p : A × I | F (p.1, mk a p.2) ∈ U} := by
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      have hst : s = t := Set.mem_singleton_iff.mp hs
      rw [hst]
      exact ht x hx
    obtain ⟨O₁, O₂, _, hO₂_open, hKO₁, htO₂, hO_sub⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton hWa hKV
    refine Filter.mem_of_superset (hO₂_open.mem_nhds (htO₂ rfl)) ?_
    intro s hs x hx
    exact hO_sub (Set.mk_mem_prod (hKO₁ hx) hs)
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset
    (Filter.prod_mem_prod hK_nhds (hV_open.mem_nhds fun x hx ↦ hK_sub hx)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact hy x hx

/-- Product-raywise continuity characterization for maps out of `A × DiscreteCone Λ` when `A` is
locally compact. -/
theorem continuous_prod_iff {A Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace Y] {F : A × DiscreteCone Λ → Y} :
    Continuous F ↔ ∀ a : Λ, Continuous (fun p : A × I ↦ F (p.1, mk a p.2)) :=
  ⟨fun hF a ↦ hF.comp (continuous_fst.prodMk ((continuous_mk a).comp continuous_snd)),
    continuous_prod_lift⟩

/-! ### Radius, radial scaling, and ray extraction -/

/-- The continuous radius coordinate `DiscreteCone Λ → [0, 1]` sending `mk a t` to `t`. -/
def radius : C(DiscreteCone Λ, I) where
  toFun := Quotient.lift (fun p : Λ × I ↦ p.2) (by
    rintro ⟨a, t⟩ ⟨b, s⟩ (⟨ht, hs⟩ | ⟨_, hts⟩)
    · rw [ht, hs]
    · exact hts)
  continuous_toFun := continuous_lift fun _ ↦ continuous_id

/-- Evaluation of `radius` on `mk a t`. -/
@[simp, grind =]
theorem radius_mk (a : Λ) (t : I) : radius (mk a t) = t := by rfl

/-- The apex has radius `0`. -/
@[simp, grind =]
theorem radius_apex [Nonempty Λ] : radius (apex (Λ := Λ)) = 0 := by rfl

/-- Every base point has radius `1`. -/
@[simp, grind =]
theorem radius_base (a : Λ) : radius (base a) = 1 := by rfl

/-- A point of `DiscreteCone Λ` equals `apex` if and only if its radius is `0`. -/
theorem eq_apex_iff [Nonempty Λ] {w : DiscreteCone Λ} : w = apex ↔ radius w = 0 := by
  induction w using ind with
  | h a t =>
    simp only [radius_mk, apex_def, mk_eq_iff, and_true]
    exact ⟨fun h ↦ h.elim id And.right, Or.inl⟩

/-- A point of `DiscreteCone Λ` lies in `baseSet Λ` if and only if its radius is `1`. -/
@[simp, grind =]
theorem mem_baseSet_iff {w : DiscreteCone Λ} : w ∈ baseSet Λ ↔ radius w = 1 := by
  induction w using ind with
  | h a t =>
    simp only [baseSet_def, Set.mem_range, base_def, mk_eq_iff, radius_mk]
    constructor
    · rintro ⟨b, ⟨h1, _⟩ | ⟨_, ht⟩⟩
      · exact absurd h1 one_ne_zero
      · exact ht.symm
    · exact fun ht ↦ ⟨a, Or.inr ⟨rfl, ht.symm⟩⟩

/-- Continuous radial scaling `(s, mk a t) ↦ mk a (s * t)` on `DiscreteCone Λ`. -/
def scale : C(I × DiscreteCone Λ, DiscreteCone Λ) where
  toFun p := Quotient.liftOn p.2 (fun q : Λ × I ↦ mk q.1 (p.1 * q.2)) (by
    rintro ⟨a, t⟩ ⟨b, r⟩ (⟨ht, hr⟩ | ⟨rfl, rfl⟩)
    · change t = 0 at ht
      change r = 0 at hr
      subst ht; subst hr
      simp only [mul_zero]
      exact mk_zero_eq a b
    · rfl)
  continuous_toFun := continuous_prod_lift fun a ↦
    (continuous_mk a).comp (continuous_fst.mul continuous_snd)

/-- Evaluation of `scale` on `(s, mk a t)`. -/
@[simp, grind =]
theorem scale_mk (s : I) (a : Λ) (t : I) : scale (s, mk a t) = mk a (s * t) := by rfl

/-- Scaling by `0` collapses every point to `apex`. -/
@[simp, grind =]
theorem scale_zero [Nonempty Λ] (w : DiscreteCone Λ) : scale (0, w) = apex := by
  induction w using ind with
  | h _ _ => simp

/-- Scaling by `1` is the identity on `DiscreteCone Λ`. -/
@[simp, grind =]
theorem scale_one (w : DiscreteCone Λ) : scale (1, w) = w := by
  induction w using ind with
  | h _ _ => simp

/-- Scaling fixes `apex`. -/
@[simp, grind =]
theorem scale_apex [Nonempty Λ] (s : I) : scale (s, (apex : DiscreteCone Λ)) = apex := by
  rw [apex_def, scale_mk, mul_zero, mk_zero]

/-- Radius transforms multiplicatively under `scale`. -/
@[simp, grind =]
theorem radius_scale (s : I) (w : DiscreteCone Λ) : radius (scale (s, w)) = s * radius w := by
  induction w using ind with
  | h _ _ => rfl

private theorem exists_mk_radius (w : DiscreteCone Λ) : ∃ a : Λ, mk a (radius w) = w :=
  ind (fun a _ ↦ ⟨a, rfl⟩) w

/-- The unique ray index of a point of `DiscreteCone Λ` having strictly positive radius. -/
noncomputable def rayOfRadiusPos (w : DiscreteCone Λ) (_hw : 0 < (radius w : ℝ)) : Λ :=
  Classical.choose (exists_mk_radius w)

/-- Reconstructing a positive-radius point from its ray index and radius. -/
theorem mk_rayOfRadiusPos (w : DiscreteCone Λ) (hw : 0 < (radius w : ℝ)) :
    mk (rayOfRadiusPos w hw) (radius w) = w :=
  Classical.choose_spec (exists_mk_radius w)

/-- Uniqueness of the ray index for positive-radius points. -/
@[simp]
theorem rayOfRadiusPos_mk (a : Λ) (t : I) (ht : 0 < (radius (mk a t) : ℝ)) :
    rayOfRadiusPos (mk a t) ht = a := by
  have h := mk_rayOfRadiusPos (mk a t) ht
  rw [radius_mk, mk_eq_iff] at h
  rcases h with ⟨ht0, _⟩ | ⟨hab, _⟩
  · rw [radius_mk, ht0] at ht
    exact absurd ht (lt_irrefl 0)
  · exact hab

/-! ### Open subsets, separation, contractibility, and punctured-cone structure -/

/-- The open positive ray `{mk a t | 0 < t}` indexed by `a : Λ`. -/
def raySet (a : Λ) : Set (DiscreteCone Λ) :=
  {w | ∃ t : I, 0 < (t : ℝ) ∧ w = mk a t}

/-- Definitional unfolding of `DiscreteCone.raySet`. -/
theorem raySet_def (a : Λ) :
    raySet a = {w | ∃ t : I, 0 < (t : ℝ) ∧ w = mk a t} := by rfl

/-- Membership characterization for `raySet a` on `mk b t`. -/
@[simp]
theorem mk_mem_raySet_iff {a b : Λ} {t : I} :
    mk b t ∈ raySet a ↔ b = a ∧ 0 < (t : ℝ) := by
  constructor
  · rintro ⟨s, hs, hEq⟩
    rcases mk_eq_iff.mp hEq with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
    · rw [hs0] at hs; exact absurd hs (lt_irrefl 0)
    · exact ⟨rfl, hs⟩
  · rintro ⟨rfl, ht⟩
    exact ⟨t, ht, rfl⟩

/-- Each open positive ray `raySet a` is open in `DiscreteCone Λ`. -/
theorem isOpen_raySet (a : Λ) : IsOpen (raySet a) := by
  rw [isOpen_iff]
  intro b
  by_cases hba : b = a
  · subst hba
    have hEq : {t : I | mk b t ∈ raySet b} = {t : I | (0 : ℝ) < (t : ℝ)} := by ext t; simp
    rw [hEq]
    exact isOpen_lt continuous_const continuous_subtype_val
  · have hEq : {t : I | mk b t ∈ raySet a} = ∅ := by ext t; simp [hba]
    rw [hEq]
    exact isOpen_empty

/-- Distinct open positive rays are disjoint. -/
theorem disjoint_raySet {a b : Λ} (hab : a ≠ b) : Disjoint (raySet a) (raySet b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, _, rfl⟩ hwb
  exact hab (mk_mem_raySet_iff.mp hwb).1

/-- The set of points of strictly positive radius is open in `DiscreteCone Λ`. -/
theorem isOpen_radius_pos : IsOpen {w : DiscreteCone Λ | 0 < (radius w : ℝ)} :=
  isOpen_lt continuous_const (continuous_subtype_val.comp radius.continuous)

/-- The set of points of radius strictly less than `1` is open in `DiscreteCone Λ`. -/
theorem isOpen_radius_lt_one : IsOpen {w : DiscreteCone Λ | (radius w : ℝ) < 1} :=
  isOpen_lt (continuous_subtype_val.comp radius.continuous) continuous_const

/-- The base set `baseSet Λ` is closed in `DiscreteCone Λ`. -/
theorem isClosed_baseSet : IsClosed (baseSet Λ) := by
  have hEq : baseSet Λ = radius ⁻¹' ({1} : Set I) := by ext w; simp
  rw [hEq]
  exact isClosed_singleton.preimage radius.continuous

/-- The union of the open positive rays equals the positive-radius locus. -/
theorem iUnion_raySet_eq_radius_pos :
    (⋃ a : Λ, raySet a) = {w : DiscreteCone Λ | 0 < (radius w : ℝ)} := by
  ext w
  induction w using ind with
  | h a t =>
    simp only [Set.mem_iUnion, mk_mem_raySet_iff, Set.mem_ofPred_eq, radius_mk]
    exact ⟨fun ⟨_, _, ht⟩ ↦ ht, fun ht ↦ ⟨a, rfl, ht⟩⟩

/-- `DiscreteCone Λ` is Hausdorff (`T2Space`) for every index type `Λ`. -/
instance instT2Space : T2Space (DiscreteCone Λ) where
  t2 w₁ w₂ hne := by
    induction w₁ using ind with
    | h a₁ t₁ =>
      induction w₂ using ind with
      | h a₂ t₂ =>
        by_cases ht : t₁ = t₂
        · subst ht
          have htpos : 0 < (t₁ : ℝ) := by
            rcases eq_or_lt_of_le t₁.2.1 with h0 | hpos
            · exfalso
              have ht0 : t₁ = 0 := Subtype.ext h0.symm
              exact hne (by rw [ht0]; exact mk_zero_eq a₁ a₂)
            · exact hpos
          have ha : a₁ ≠ a₂ := fun h ↦ hne (by rw [h])
          exact ⟨raySet a₁, raySet a₂, isOpen_raySet a₁, isOpen_raySet a₂,
            mk_mem_raySet_iff.mpr ⟨rfl, htpos⟩, mk_mem_raySet_iff.mpr ⟨rfl, htpos⟩,
            disjoint_raySet ha⟩
        · obtain ⟨U, V, hU, hV, ht₁, ht₂, hUV⟩ := t2_separation ht
          exact ⟨radius ⁻¹' U, radius ⁻¹' V, hU.preimage radius.continuous,
            hV.preimage radius.continuous, ht₁, ht₂, hUV.preimage radius⟩

/-- Every nonempty `DiscreteCone Λ` is contractible via radial scaling `scale`. -/
instance instContractibleSpace [Nonempty Λ] : ContractibleSpace (DiscreteCone Λ) :=
  ⟨⟨{ toFun := ContinuousMap.const _ ()
      invFun := ContinuousMap.const _ apex
      left_inv := ⟨{
        toFun := fun p ↦ scale (p.1, p.2)
        continuous_toFun := scale.continuous
        map_zero_left := fun w ↦ by simp
        map_one_left := fun w ↦ by simp }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- The open cone `{w : DiscreteCone Λ | radius w < 1}` is contractible whenever `Λ` is
nonempty. -/
theorem contractibleSpace_radius_lt_one [Nonempty Λ] :
    ContractibleSpace {w : DiscreteCone Λ | (radius w : ℝ) < 1} := by
  have hlt : ∀ (s : I) (w : {w : DiscreteCone Λ | (radius w : ℝ) < 1}),
      (radius (scale (s, w.1)) : ℝ) < 1 := by
    intro s w
    simp only [radius_scale, Set.Icc.coe_mul]
    calc (s : ℝ) * (radius w.1 : ℝ)
        ≤ 1 * (radius w.1 : ℝ) := mul_le_mul_of_nonneg_right s.2.2 (radius w.1).2.1
      _ = (radius w.1 : ℝ) := one_mul _
      _ < 1 := w.2
  have hcont : Continuous (fun p : I × {w : DiscreteCone Λ | (radius w : ℝ) < 1} ↦
      (⟨scale (p.1, p.2.1), hlt p.1 p.2⟩ : {w : DiscreteCone Λ | (radius w : ℝ) < 1})) :=
    (scale.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  exact ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ (⟨apex, by simp⟩ : {w : DiscreteCone Λ | (radius w : ℝ) < 1})
    left_inv := ⟨{
      toFun := fun p ↦ ⟨scale (p.1, p.2.1), hlt p.1 p.2⟩
      continuous_toFun := hcont
      map_zero_left := fun _ ↦ Subtype.ext (by simp)
      map_one_left := fun _ ↦ Subtype.ext (by simp) }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

private lemma radius_mem_Ioc_of_mem_raySet {a : Λ} {w : DiscreteCone Λ} (hw : w ∈ raySet a) :
    radius w ∈ Set.Ioc (0 : I) 1 := by
  rcases hw with ⟨t, ht, rfl⟩
  rw [radius_mk]
  exact ⟨Subtype.coe_lt_coe.mp ht, t.2.2⟩

/-- Each open positive ray `raySet a` is homeomorphic to `(0, 1]`. -/
noncomputable def rayHomeomorphIoc (a : Λ) : raySet a ≃ₜ Set.Ioc (0 : I) 1 where
  toFun w := ⟨radius w.1, radius_mem_Ioc_of_mem_raySet w.2⟩
  invFun t := ⟨mk a t.1, ⟨t.1, Subtype.coe_lt_coe.mpr t.2.1, rfl⟩⟩
  left_inv w := by
    rcases w with ⟨w, ⟨t, _, rfl⟩⟩
    exact Subtype.ext (by simp)
  right_inv t := Subtype.ext (by simp)
  continuous_toFun := (radius.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_mk a).comp continuous_subtype_val).subtype_mk _

/-- The positive-radius locus of `DiscreteCone Λ` is homeomorphic to `Λ × (0, 1]` when `Λ` carries
the discrete topology. -/
noncomputable def radiusPosHomeomorph (Λ : Type u) [TopologicalSpace Λ] [DiscreteTopology Λ] :
    {w : DiscreteCone Λ | 0 < (radius w : ℝ)} ≃ₜ Λ × Set.Ioc (0 : I) 1 where
  toFun w :=
    (rayOfRadiusPos w.1 w.2,
      ⟨radius w.1, Subtype.coe_lt_coe.mp w.2, (radius w.1).2.2⟩)
  invFun p := ⟨mk p.1 p.2.1, by
    change 0 < (radius (mk p.1 p.2.1) : ℝ)
    rw [radius_mk]
    exact Subtype.coe_lt_coe.mpr p.2.2.1⟩
  left_inv := by rintro ⟨w, hw⟩; exact Subtype.ext (mk_rayOfRadiusPos w hw)
  right_inv := by
    rintro ⟨a, ⟨t, ht⟩⟩
    ext
    · exact rayOfRadiusPos_mk a t (by rw [radius_mk]; exact Subtype.coe_lt_coe.mpr ht.1)
    · rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ((radius.continuous.comp continuous_subtype_val).subtype_mk _)
    rw [continuous_def]
    intro S _
    have hpre : (fun w : {w : DiscreteCone Λ | 0 < (radius w : ℝ)} ↦
        rayOfRadiusPos w.1 w.2) ⁻¹' S = Subtype.val ⁻¹' (⋃ a ∈ S, raySet a) := by
      ext ⟨w, hw⟩
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hS
        exact ⟨rayOfRadiusPos w hw, hS, ⟨radius w, hw, (mk_rayOfRadiusPos w hw).symm⟩⟩
      · rintro ⟨a, haS, ⟨t, _, rfl⟩⟩
        rw [rayOfRadiusPos_mk a t hw]
        exact haS
    rw [hpre]
    exact (isOpen_biUnion fun a _ ↦ isOpen_raySet a).preimage continuous_subtype_val
  continuous_invFun := by
    have hmk : Continuous (fun p : Λ × I ↦ mk p.1 p.2) := by
      rw [continuous_def]
      intro U hU
      have hEq : (fun p : Λ × I ↦ mk p.1 p.2) ⁻¹' U =
          ⋃ a : Λ, ({a} : Set Λ) ×ˢ {t : I | mk a t ∈ U} := by ext ⟨a, t⟩; simp
      rw [hEq]
      exact isOpen_iUnion fun a ↦ (isOpen_discrete _).prod (isOpen_iff.mp hU a)
    exact (hmk.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-! ### Compactness ray-finiteness -/

/-- Every compact subset of `DiscreteCone Λ` intersects only finitely many positive rays. -/
theorem finite_rays_of_isCompact {K : Set (DiscreteCone Λ)} (hK : IsCompact K) :
    {a : Λ | ∃ t : I, 0 < (t : ℝ) ∧ mk a t ∈ K}.Finite := by
  classical
  let S : Set Λ := {a : Λ | ∃ t : I, 0 < (t : ℝ) ∧ mk a t ∈ K}
  let witness : Λ → I := fun a ↦ if h : a ∈ S then Classical.choose h else 1
  have hwitness_pos : ∀ a : Λ, 0 < (witness a : ℝ) := by
    intro a; dsimp only [witness]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · norm_num
  have hwitness_mem : ∀ {a : Λ}, a ∈ S → mk a (witness a) ∈ K := by
    intro a h; dsimp only [witness]; split_ifs
    exact (Classical.choose_spec h).2
  let U₀ : Set (DiscreteCone Λ) :=
    {w | ∀ (a : Λ) (t : I), w = mk a t → (t : ℝ) < (witness a : ℝ)}
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff]
    intro a
    have hEq : {t : I | mk a t ∈ U₀} = {t : I | (t : ℝ) < (witness a : ℝ)} := by
      ext t
      simp only [Set.mem_ofPred_eq, U₀]
      refine ⟨fun h ↦ h a t rfl, fun ht b s hEq ↦ ?_⟩
      rcases mk_eq_iff.mp hEq with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
      · rw [hs0]; exact hwitness_pos b
      · exact ht
    rw [hEq]
    exact isOpen_lt continuous_subtype_val continuous_const
  let V : Option Λ → Set (DiscreteCone Λ)
    | none => U₀
    | some a => raySet a
  have hV_open : ∀ o : Option Λ, IsOpen (V o) := by
    rintro (_ | a)
    · exact hU₀_open
    · exact isOpen_raySet a
  have hcover : K ⊆ ⋃ o : Option Λ, V o := by
    intro w _
    induction w using ind with
    | h a t =>
      rcases eq_or_lt_of_le t.2.1 with h0 | hpos
      · refine Set.mem_iUnion.mpr ⟨none, fun b s hEq ↦ ?_⟩
        have ht0 : t = 0 := Subtype.ext h0.symm
        rw [ht0, mk_eq_iff] at hEq
        rcases hEq with ⟨_, hs0⟩ | ⟨_, hs0⟩
        · rw [hs0]; exact hwitness_pos b
        · rw [← hs0]; exact hwitness_pos b
      · exact Set.mem_iUnion.mpr ⟨some a, mk_mem_raySet_iff.mpr ⟨rfl, hpos⟩⟩
  obtain ⟨F, hKF⟩ := hK.elim_finite_subcover V hV_open hcover
  refine ((F.eraseNone : Finset Λ).finite_toSet).subset fun a ha ↦ ?_
  have hmem := hKF (hwitness_mem ha)
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨o, hoF, hwo⟩
  cases o with
  | none => exact absurd (hwo a (witness a) rfl) (lt_irrefl _)
  | some b =>
    have hba : a = b := (mk_mem_raySet_iff.mp hwo).1
    subst hba
    exact Finset.mem_eraseNone.mpr hoF

/-! ### Functoriality, `(Fin 2)` identification, and pair retracts -/

/-- Functorial map on discrete cones induced by a function `φ : Λ₁ → Λ₂`. -/
def map {Λ₁ : Type u} {Λ₂ : Type v} (φ : Λ₁ → Λ₂) :
    C(DiscreteCone Λ₁, DiscreteCone Λ₂) where
  toFun := Quotient.lift (fun p : Λ₁ × I ↦ mk (φ p.1) p.2) (by
    rintro ⟨a, t⟩ ⟨b, s⟩ (⟨ht, hs⟩ | ⟨rfl, rfl⟩)
    · rw [ht, hs]; exact mk_zero_eq (φ a) (φ b)
    · rfl)
  continuous_toFun := continuous_lift fun a ↦ continuous_mk (φ a)

/-- Evaluation of `map φ` on `mk a t`. -/
@[simp, grind =]
theorem map_mk {Λ₁ : Type u} {Λ₂ : Type v} (φ : Λ₁ → Λ₂) (a : Λ₁) (t : I) :
    map φ (mk a t) = mk (φ a) t := by rfl

/-- Evaluation of `map φ` on `base a`. -/
@[simp, grind =]
theorem map_base {Λ₁ : Type u} {Λ₂ : Type v} (φ : Λ₁ → Λ₂) (a : Λ₁) :
    map φ (base a) = base (φ a) := by rfl

/-- `map φ` sends `apex` to `apex`. -/
@[simp, grind =]
theorem map_apex {Λ₁ : Type u} {Λ₂ : Type v} [Nonempty Λ₁] [Nonempty Λ₂] (φ : Λ₁ → Λ₂) :
    map φ apex = apex := by
  rw [apex_def, map_mk, mk_zero]

/-- `map φ` preserves the radius coordinate. -/
@[simp, grind =]
theorem radius_map {Λ₁ : Type u} {Λ₂ : Type v} (φ : Λ₁ → Λ₂) (w : DiscreteCone Λ₁) :
    radius (map φ w) = radius w := by
  induction w using ind with
  | h _ _ => rfl

/-- Functoriality on the identity map. -/
@[simp]
theorem map_id : map (id : Λ → Λ) = ContinuousMap.id (DiscreteCone Λ) := by
  ext w
  induction w using ind with
  | h _ _ => rfl

/-- Functoriality under function composition. -/
theorem map_comp {Λ₁ : Type u} {Λ₂ : Type v} {Λ₃ : Type w}
    (ψ : Λ₂ → Λ₃) (φ : Λ₁ → Λ₂) :
    map (ψ ∘ φ) = (map ψ).comp (map φ) := by
  ext w
  induction w using ind with
  | h _ _ => rfl

/-- Every induced cone map sends `baseSet Λ₁` into `baseSet Λ₂`. -/
theorem mapsTo_baseSet {Λ₁ : Type u} {Λ₂ : Type v} (φ : Λ₁ → Λ₂) :
    Set.MapsTo (map φ) (baseSet Λ₁) (baseSet Λ₂) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨φ a, rfl⟩

/-- An equivalence of index types induces a homeomorphism of discrete cones. -/
def homeomorphOfEquiv {Λ₁ : Type u} {Λ₂ : Type v} (e : Λ₁ ≃ Λ₂) :
    DiscreteCone Λ₁ ≃ₜ DiscreteCone Λ₂ where
  toFun := map e
  invFun := map e.symm
  left_inv w := by induction w using ind with | h _ _ => simp
  right_inv w := by induction w using ind with | h _ _ => simp
  continuous_toFun := (map e).continuous
  continuous_invFun := (map e.symm).continuous

/-- Evaluation of `homeomorphOfEquiv e` on `mk a t`. -/
@[simp, grind =]
theorem homeomorphOfEquiv_mk {Λ₁ : Type u} {Λ₂ : Type v} (e : Λ₁ ≃ Λ₂) (a : Λ₁) (t : I) :
    homeomorphOfEquiv e (mk a t) = mk (e a) t := by rfl

/-- The inverse of `homeomorphOfEquiv e` is `homeomorphOfEquiv e.symm`. -/
@[simp]
theorem homeomorphOfEquiv_symm {Λ₁ : Type u} {Λ₂ : Type v} (e : Λ₁ ≃ Λ₂) :
    (homeomorphOfEquiv e).symm = homeomorphOfEquiv e.symm := by rfl

/-- `homeomorphOfEquiv e` maps `baseSet Λ₁` onto `baseSet Λ₂`. -/
theorem image_homeomorphOfEquiv_baseSet {Λ₁ : Type u} {Λ₂ : Type v} (e : Λ₁ ≃ Λ₂) :
    homeomorphOfEquiv e '' baseSet Λ₁ = baseSet Λ₂ := by
  ext w
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨e a, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨base (e.symm b), ⟨e.symm b, rfl⟩, by simp [base_def]⟩

/-- Clamping a real number into `[0, 1]`. -/
private def clamp01 (x : ℝ) : I :=
  ⟨min (max x 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem continuous_clamp01 : Continuous clamp01 :=
  ((continuous_id.max continuous_const).min continuous_const).subtype_mk _

private theorem clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (clamp01 x : ℝ) = x := by
  simp [clamp01, max_eq_left h0, min_eq_left h1]

private def finTwoToIcc (w : DiscreteCone (Fin 2)) : Set.Icc (-1 : ℝ) 1 :=
  Quotient.lift
    (fun p : Fin 2 × I ↦
      if p.1 = 0 then
        (⟨-(p.2 : ℝ), by linarith [p.2.2.1, p.2.2.2], by linarith [p.2.2.1, p.2.2.2]⟩ :
          Set.Icc (-1 : ℝ) 1)
      else
        (⟨(p.2 : ℝ), by linarith [p.2.2.1, p.2.2.2], p.2.2.2⟩ : Set.Icc (-1 : ℝ) 1))
    (by
      rintro ⟨a, t⟩ ⟨b, s⟩ (⟨ht, hs⟩ | ⟨rfl, rfl⟩)
      · change t = 0 at ht; change s = 0 at hs
        subst ht; subst hs; ext; split_ifs <;> simp
      · rfl) w

/-- The canonical homeomorphism `DiscreteCone (Fin 2) ≃ₜ [-1, 1]` sending `mk 0 t ↦ -t` and
`mk 1 t ↦ t`. -/
noncomputable def finTwoHomeomorphIcc : DiscreteCone (Fin 2) ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun := finTwoToIcc
  invFun x :=
    if (x : ℝ) ≤ 0 then mk (0 : Fin 2) (clamp01 (-(x : ℝ)))
    else mk (1 : Fin 2) (clamp01 (x : ℝ))
  left_inv w := by
    induction w using ind with
    | h a t =>
      fin_cases a
      · have hval : (finTwoToIcc (mk (0 : Fin 2) t) : ℝ) = -(t : ℝ) := rfl
        have hle : (finTwoToIcc (mk (0 : Fin 2) t) : ℝ) ≤ 0 := by
          rw [hval]; exact neg_nonpos.mpr t.2.1
        change (if (finTwoToIcc (mk (0 : Fin 2) t) : ℝ) ≤ 0 then
          mk (0 : Fin 2) (clamp01 (-(finTwoToIcc (mk (0 : Fin 2) t) : ℝ)))
          else mk (1 : Fin 2) (clamp01 (finTwoToIcc (mk (0 : Fin 2) t) : ℝ))) = mk (0 : Fin 2) t
        rw [ite_eq_left hle]
        congr 1; ext
        rw [hval, neg_neg, clamp01_of_mem t.2.1 t.2.2]
      · have hval : (finTwoToIcc (mk (1 : Fin 2) t) : ℝ) = (t : ℝ) := rfl
        change (if (finTwoToIcc (mk (1 : Fin 2) t) : ℝ) ≤ 0 then
          mk (0 : Fin 2) (clamp01 (-(finTwoToIcc (mk (1 : Fin 2) t) : ℝ)))
          else mk (1 : Fin 2) (clamp01 (finTwoToIcc (mk (1 : Fin 2) t) : ℝ))) = mk (1 : Fin 2) t
        split_ifs with hle
        · have htle : (t : ℝ) ≤ 0 := hval ▸ hle
          have ht0 : (t : ℝ) = 0 := le_antisymm htle t.2.1
          have hcl : clamp01 (-(finTwoToIcc (mk (1 : Fin 2) t) : ℝ)) = 0 :=
            Subtype.ext (by rw [hval, ht0]; simp [clamp01])
          have ht' : t = 0 := Subtype.ext ht0
          rw [hcl, ht']
          exact mk_zero_eq 0 1
        · congr 1; ext
          rw [hval]
          exact clamp01_of_mem t.2.1 t.2.2
  right_inv x := by
    ext
    dsimp only
    split_ifs with hle
    · change -(clamp01 (-(x : ℝ)) : ℝ) = (x : ℝ)
      rw [clamp01_of_mem (by linarith) (by linarith [x.2.1]), neg_neg]
    · change (clamp01 (x : ℝ) : ℝ) = (x : ℝ)
      exact clamp01_of_mem (by linarith) x.2.2
  continuous_toFun := by
    refine continuous_lift fun a ↦ ?_
    fin_cases a
    · exact continuous_subtype_val.neg.subtype_mk _
    · exact continuous_subtype_val.subtype_mk _
  continuous_invFun := by
    refine Continuous.if_le
      ((continuous_mk (0 : Fin 2)).comp (continuous_clamp01.comp continuous_subtype_val.neg))
      ((continuous_mk (1 : Fin 2)).comp (continuous_clamp01.comp continuous_subtype_val))
      continuous_subtype_val continuous_const fun x hx ↦ ?_
    have h0 : clamp01 (-(x : ℝ)) = 0 := Subtype.ext (by simp [hx, clamp01])
    have h1 : clamp01 (x : ℝ) = 0 := Subtype.ext (by simp [hx, clamp01])
    rw [h0, h1]
    exact mk_zero_eq 0 1

/-- Value of `finTwoHomeomorphIcc` on ray `0`. -/
@[simp, grind =]
theorem finTwoHomeomorphIcc_mk_zero (t : I) :
    (finTwoHomeomorphIcc (mk (0 : Fin 2) t) : ℝ) = -(t : ℝ) := by rfl

/-- Value of `finTwoHomeomorphIcc` on ray `1`. -/
@[simp, grind =]
theorem finTwoHomeomorphIcc_mk_one (t : I) :
    (finTwoHomeomorphIcc (mk (1 : Fin 2) t) : ℝ) = (t : ℝ) := by rfl

/-- `finTwoHomeomorphIcc` sends `apex` to `0`. -/
@[simp, grind =]
theorem finTwoHomeomorphIcc_apex :
    (finTwoHomeomorphIcc (apex (Λ := Fin 2)) : ℝ) = 0 := by
  rw [← mk_zero (1 : Fin 2), finTwoHomeomorphIcc_mk_one]; rfl

/-- `finTwoHomeomorphIcc` sends `base 0` to `-1`. -/
@[simp, grind =]
theorem finTwoHomeomorphIcc_base_zero :
    (finTwoHomeomorphIcc (base (0 : Fin 2)) : ℝ) = -1 := by rfl

/-- `finTwoHomeomorphIcc` sends `base 1` to `1`. -/
@[simp, grind =]
theorem finTwoHomeomorphIcc_base_one :
    (finTwoHomeomorphIcc (base (1 : Fin 2)) : ℝ) = 1 := by rfl

/-- `finTwoHomeomorphIcc` carries `baseSet (Fin 2)` onto `unitIntervalBoundary`. -/
theorem image_finTwoHomeomorphIcc_baseSet :
    finTwoHomeomorphIcc '' baseSet (Fin 2) = unitIntervalBoundary := by
  ext x
  simp only [Set.mem_image, baseSet_def, Set.mem_range, mem_unitIntervalBoundary_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    fin_cases a
    · exact Or.inl finTwoHomeomorphIcc_base_zero
    · exact Or.inr finTwoHomeomorphIcc_base_one
  · rintro (hx | hx)
    · exact ⟨base 0, ⟨0, rfl⟩, Subtype.ext (finTwoHomeomorphIcc_base_zero.trans hx.symm)⟩
    · exact ⟨base 1, ⟨1, rfl⟩, Subtype.ext (finTwoHomeomorphIcc_base_one.trans hx.symm)⟩

/-- Whenever `Λ` has at least two elements, the pair `([-1, 1], {-1, 1})` is a retract of
`(DiscreteCone Λ, baseSet Λ)`. -/
theorem exists_pairRetract_icc_of_nontrivial [Nontrivial Λ] :
    ∃ (i : C(Set.Icc (-1 : ℝ) 1, DiscreteCone Λ))
      (r : C(DiscreteCone Λ, Set.Icc (-1 : ℝ) 1)),
      r.comp i = ContinuousMap.id _ ∧
      Set.MapsTo i unitIntervalBoundary (baseSet Λ) ∧
      Set.MapsTo r (baseSet Λ) unitIntervalBoundary := by
  classical
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne Λ
  let φ : Fin 2 → Λ := fun j ↦ if j = 0 then a₀ else a₁
  let ψ : Λ → Fin 2 := fun a ↦ if a = a₀ then 0 else 1
  have hψφ : ψ ∘ φ = id := by
    funext j; fin_cases j <;> simp [φ, ψ, hne.symm]
  let i : C(Set.Icc (-1 : ℝ) 1, DiscreteCone Λ) :=
    (map φ).comp (ContinuousMap.mk finTwoHomeomorphIcc.symm finTwoHomeomorphIcc.symm.continuous)
  let r : C(DiscreteCone Λ, Set.Icc (-1 : ℝ) 1) :=
    (ContinuousMap.mk finTwoHomeomorphIcc finTwoHomeomorphIcc.continuous).comp (map ψ)
  refine ⟨i, r, ?_, ?_, ?_⟩
  · ext x
    change (finTwoHomeomorphIcc (map ψ (map φ (finTwoHomeomorphIcc.symm x))) : ℝ) = (x : ℝ)
    have hcomp : map ψ (map φ (finTwoHomeomorphIcc.symm x)) = finTwoHomeomorphIcc.symm x := by
      have h := DFunLike.congr_fun (map_comp ψ φ) (finTwoHomeomorphIcc.symm x)
      rw [hψφ, map_id] at h
      exact h.symm
    rw [hcomp, Homeomorph.apply_symm_apply]
  · intro x hx
    rw [← image_finTwoHomeomorphIcc_baseSet] at hx
    rcases hx with ⟨w, hw, rfl⟩
    change map φ (finTwoHomeomorphIcc.symm (finTwoHomeomorphIcc w)) ∈ baseSet Λ
    rw [Homeomorph.symm_apply_apply]
    exact mapsTo_baseSet φ hw
  · intro w hw
    rw [← image_finTwoHomeomorphIcc_baseSet]
    exact ⟨map ψ w, mapsTo_baseSet ψ hw, rfl⟩

/-! ### Explicit pair homotopy on `DiscreteCone Λ` -/

private def sqBdry : Set (ℝ × ℝ) := {p | max |p.1| |p.2| = 1}

private theorem isCompact_sqBdry : IsCompact sqBdry := by
  have hsub : sqBdry ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ h
    exact ⟨abs_le.mp ((le_max_left _ _).trans_eq h), abs_le.mp ((le_max_right _ _).trans_eq h)⟩
  have hcl : IsClosed sqBdry :=
    isClosed_eq ((continuous_fst.abs).max (continuous_snd.abs)) continuous_const
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

private noncomputable def bdryMap [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ) (p : sqBdry) : DiscreteCone Λ :=
  let _ := Classical.propDecidable
  if p.1.1 = -1 then f (mk a (clamp01 ((p.1.2 + 1) / 2)))
  else if p.1.1 = 1 then mk a (clamp01 ((p.1.2 + 1) / 2))
  else if p.1.2 = 1 then base a
  else scale (unitInterval.symm (clamp01 ((p.1.1 + 1) / 2)), f apex)

private theorem bdryMap_eq_left [Nonempty Λ] (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ)
    (p : sqBdry) (hx : p.1.1 = -1) :
    bdryMap f a p = f (mk a (clamp01 ((p.1.2 + 1) / 2))) := by
  simp [bdryMap, hx]

private theorem bdryMap_eq_right [Nonempty Λ] (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ)
    (p : sqBdry) (hx : p.1.1 = 1) :
    bdryMap f a p = mk a (clamp01 ((p.1.2 + 1) / 2)) := by
  dsimp only [bdryMap]
  split_ifs with h1
  · linarith
  · rfl

private theorem bdryMap_eq_top [Nonempty Λ] (f : C(DiscreteCone Λ, DiscreteCone Λ))
    (hf : ∀ b : Λ, f (base b) = base b) (a : Λ) (p : sqBdry) (hy : p.1.2 = 1) :
    bdryMap f a p = base a := by
  have h1 : clamp01 ((p.1.2 + 1) / 2) = 1 :=
    Subtype.ext (by rw [hy]; norm_num [clamp01])
  dsimp only [bdryMap]
  split_ifs
  · rw [h1]; exact hf a
  · rw [h1]; rfl
  · rfl

private theorem bdryMap_eq_bot [Nonempty Λ] (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ)
    (p : sqBdry) (hy : p.1.2 = -1) :
    bdryMap f a p = scale (unitInterval.symm (clamp01 ((p.1.1 + 1) / 2)), f apex) := by
  have h0 : clamp01 ((p.1.2 + 1) / 2) = 0 :=
    Subtype.ext (by rw [hy]; norm_num [clamp01])
  dsimp only [bdryMap]
  split_ifs with h1 h2 h3
  · have hx0 : clamp01 ((p.1.1 + 1) / 2) = 0 := Subtype.ext (by rw [h1]; norm_num [clamp01])
    rw [h0, hx0, mk_zero, unitInterval.symm_zero, scale_one]
  · have hx1 : clamp01 ((p.1.1 + 1) / 2) = 1 := Subtype.ext (by rw [h2]; norm_num [clamp01])
    rw [h0, hx1, mk_zero, unitInterval.symm_one, scale_zero]
  · linarith
  · rfl

private theorem continuous_bdryMap [Nonempty Λ] (f : C(DiscreteCone Λ, DiscreteCone Λ))
    (hf : ∀ b : Λ, f (base b) = base b) (a : Λ) : Continuous (bdryMap f a) := by
  let L : Set sqBdry := {p | p.1.1 = -1}
  let R : Set sqBdry := {p | p.1.1 = 1}
  let T : Set sqBdry := {p | p.1.2 = 1}
  let B : Set sqBdry := {p | p.1.2 = -1}
  have hL_cl : IsClosed L :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hR_cl : IsClosed R :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hT_cl : IsClosed T :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hB_cl : IsClosed B :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hy_cont : Continuous (fun p : sqBdry ↦ clamp01 ((p.1.2 + 1) / 2)) :=
    continuous_clamp01.comp (((continuous_snd.comp continuous_subtype_val).add
      continuous_const).div_const 2)
  have hx_cont : Continuous (fun p : sqBdry ↦ clamp01 ((p.1.1 + 1) / 2)) :=
    continuous_clamp01.comp (((continuous_fst.comp continuous_subtype_val).add
      continuous_const).div_const 2)
  have hL_cont : ContinuousOn (bdryMap f a) L :=
    (f.continuous.comp ((continuous_mk a).comp hy_cont)).continuousOn.congr
      fun p hp ↦ bdryMap_eq_left f a p hp
  have hR_cont : ContinuousOn (bdryMap f a) R :=
    ((continuous_mk a).comp hy_cont).continuousOn.congr fun p hp ↦ bdryMap_eq_right f a p hp
  have hT_cont : ContinuousOn (bdryMap f a) T :=
    continuousOn_const.congr fun p hp ↦ bdryMap_eq_top f hf a p hp
  have hB_cont : ContinuousOn (bdryMap f a) B :=
    (scale.continuous.comp ((unitInterval.continuous_symm.comp hx_cont).prodMk
      continuous_const)).continuousOn.congr fun p hp ↦ bdryMap_eq_bot f a p hp
  have hcov : L ∪ R ∪ T ∪ B = Set.univ := by
    ext ⟨⟨x, y⟩, h⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, L, R, T, B]
    rcases max_choice |x| |y| with hmax | hmax
    · rcases eq_or_eq_neg_of_abs_eq (hmax.symm.trans h) with rfl | rfl
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inl (Or.inl rfl))
    · rcases eq_or_eq_neg_of_abs_eq (hmax.symm.trans h) with rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
  rw [← continuousOn_univ, ← hcov]
  exact ((hL_cont.union_of_isClosed hR_cont hL_cl hR_cl).union_of_isClosed
    hT_cont (hL_cl.union hR_cl) hT_cl).union_of_isClosed
    hB_cont ((hL_cl.union hR_cl).union hT_cl) hB_cl

private def sqRadius (p : I × I) : I :=
  ⟨max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1|,
    le_max_of_le_left (abs_nonneg _),
    max_le (abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
      (abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)⟩

private theorem continuous_sqRadius : Continuous sqRadius :=
  ((((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
    continuous_const).abs).max
    (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      continuous_const).abs)).subtype_mk _

private noncomputable def sqProj (p : I × I) (hp : (sqRadius p : ℝ) ≠ 0) : sqBdry :=
  ⟨((2 * (p.1 : ℝ) - 1) / (sqRadius p : ℝ), (2 * (p.2 : ℝ) - 1) / (sqRadius p : ℝ)), by
    have hpos : 0 < (sqRadius p : ℝ) := lt_of_le_of_ne (sqRadius p).2.1 hp.symm
    change max |(2 * (p.1 : ℝ) - 1) / (sqRadius p : ℝ)|
      |(2 * (p.2 : ℝ) - 1) / (sqRadius p : ℝ)| = 1
    rw [abs_div, abs_div, abs_of_pos hpos, max_div_div_right (le_of_lt hpos)]
    exact div_self hp⟩

private noncomputable def raySquareHomotopy [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ) (p : I × I) : DiscreteCone Λ :=
  let _ := Classical.propDecidable
  if h : (sqRadius p : ℝ) = 0 then apex
  else scale (sqRadius p, bdryMap f a (sqProj p h))

private theorem continuous_raySquareHomotopy [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (hf : ∀ b : Λ, f (base b) = base b) (a : Λ) :
    Continuous (raySquareHomotopy f a) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases h0 : (sqRadius p₀ : ℝ) = 0
  · rw [ContinuousAt, raySquareHomotopy, dite_eq_left_iff.mpr fun h ↦ absurd h0 h, tendsto_nhds]
    intro W hW_open hapexW
    have hB_cont : Continuous (bdryMap f a) := continuous_bdryMap f hf a
    have hB_comp : IsCompact (Set.range (bdryMap f a)) := by
      have : CompactSpace sqBdry := isCompact_iff_compactSpace.mp isCompact_sqBdry
      exact isCompact_range hB_cont
    have hsub : ({(0 : I)} : Set I) ×ˢ Set.range (bdryMap f a) ⊆ scale ⁻¹' W := by
      rintro ⟨s, y⟩ ⟨hs, _⟩
      have hs0 : s = 0 := Set.mem_singleton_iff.mp hs
      rw [Set.mem_preimage, hs0, scale_zero]
      exact hapexW
    obtain ⟨U, V, hU_open, _, h0U, hBV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hB_comp (hW_open.preimage scale.continuous) hsub
    have hp₀_nhds : sqRadius ⁻¹' U ∈ nhds p₀ := by
      have hsq0 : sqRadius p₀ = 0 := Subtype.ext h0
      exact (hU_open.preimage continuous_sqRadius).mem_nhds
        (by rw [Set.mem_preimage, hsq0]; exact h0U rfl)
    refine Filter.mem_of_superset hp₀_nhds fun p hp ↦ ?_
    change raySquareHomotopy f a p ∈ W
    by_cases hp0 : (sqRadius p : ℝ) = 0
    · rw [raySquareHomotopy, dite_eq_left hp0]
      exact hapexW
    · rw [raySquareHomotopy, dite_eq_right hp0]
      exact hUV ⟨hp, hBV (Set.mem_range_self _)⟩
  · have hopen : IsOpen {p : I × I | (sqRadius p : ℝ) ≠ 0} :=
      isOpen_ne.preimage (continuous_subtype_val.comp continuous_sqRadius)
    have hB_cont : Continuous (bdryMap f a) := continuous_bdryMap f hf a
    have hproj_cont : Continuous (fun p : {p : I × I | (sqRadius p : ℝ) ≠ 0} ↦
        sqProj p.1 p.2) := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (((continuous_const.mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub
          continuous_const).div (continuous_subtype_val.comp
            (continuous_sqRadius.comp continuous_subtype_val)) fun p ↦ p.2)
      · exact (((continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub
          continuous_const).div (continuous_subtype_val.comp
            (continuous_sqRadius.comp continuous_subtype_val)) fun p ↦ p.2)
    have hg_cont : Continuous (fun p : {p : I × I | (sqRadius p : ℝ) ≠ 0} ↦
        scale (sqRadius p.1, bdryMap f a (sqProj p.1 p.2))) :=
      scale.continuous.comp ((continuous_sqRadius.comp continuous_subtype_val).prodMk
        (hB_cont.comp hproj_cont))
    have hcontOn : ContinuousOn (raySquareHomotopy f a) {p : I × I | (sqRadius p : ℝ) ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg_cont.congr fun p ↦ ?_
      change scale (sqRadius p.1, bdryMap f a (sqProj p.1 p.2)) = raySquareHomotopy f a p.1
      rw [raySquareHomotopy, dite_eq_right p.2]
    exact hcontOn.continuousAt (hopen.mem_nhds h0)

private theorem sqRadius_eq_one_of_fst {p : I × I} (h : |2 * (p.1 : ℝ) - 1| = 1) :
    sqRadius p = 1 :=
  Subtype.ext (by
    change max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| = 1
    rw [h, max_eq_left (abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)])

private theorem sqRadius_eq_one_of_snd {p : I × I} (h : |2 * (p.2 : ℝ) - 1| = 1) :
    sqRadius p = 1 :=
  Subtype.ext (by
    change max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| = 1
    rw [h, max_eq_right (abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)])

private theorem raySquareHomotopy_of_sqRadius_one [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ) {p : I × I} (hr : sqRadius p = 1) :
    raySquareHomotopy f a p = bdryMap f a (sqProj p (by rw [hr]; norm_num)) := by
  have hne : (sqRadius p : ℝ) ≠ 0 := by rw [hr]; norm_num
  rw [raySquareHomotopy, dite_eq_right hne]
  have h1 : (sqRadius p, bdryMap f a (sqProj p hne)) = (1, bdryMap f a (sqProj p hne)) :=
    Prod.ext hr rfl
  rw [h1, scale_one]

private theorem raySquareHomotopy_zero_left [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ) (t : I) :
    raySquareHomotopy f a (0, t) = f (mk a t) := by
  have hr : sqRadius (0, t) = 1 := sqRadius_eq_one_of_fst (by norm_num)
  have hx : (sqProj (0, t) (by rw [hr]; norm_num)).1.1 = -1 := by
    change (2 * (0 : ℝ) - 1) / (sqRadius (0, t) : ℝ) = -1; rw [hr]; norm_num
  rw [raySquareHomotopy_of_sqRadius_one f a hr, bdryMap_eq_left f a _ hx]
  congr 2; ext
  have hy : (sqProj (0, t) (by rw [hr]; norm_num)).1.2 = 2 * (t : ℝ) - 1 := by
    change (2 * (t : ℝ) - 1) / (sqRadius (0, t) : ℝ) = 2 * (t : ℝ) - 1; rw [hr]; norm_num
  rw [hy, show (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ) by ring]
  exact clamp01_of_mem t.2.1 t.2.2

private theorem raySquareHomotopy_one_left [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ) (t : I) :
    raySquareHomotopy f a (1, t) = mk a t := by
  have hr : sqRadius (1, t) = 1 := sqRadius_eq_one_of_fst (by norm_num)
  have hx : (sqProj (1, t) (by rw [hr]; norm_num)).1.1 = 1 := by
    change (2 * (1 : ℝ) - 1) / (sqRadius (1, t) : ℝ) = 1; rw [hr]; norm_num
  rw [raySquareHomotopy_of_sqRadius_one f a hr, bdryMap_eq_right f a _ hx]
  congr 1; ext
  have hy : (sqProj (1, t) (by rw [hr]; norm_num)).1.2 = 2 * (t : ℝ) - 1 := by
    change (2 * (t : ℝ) - 1) / (sqRadius (1, t) : ℝ) = 2 * (t : ℝ) - 1; rw [hr]; norm_num
  rw [hy, show (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ) by ring]
  exact clamp01_of_mem t.2.1 t.2.2

private theorem raySquareHomotopy_one_right [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (hf : ∀ b : Λ, f (base b) = base b)
    (a : Λ) (s : I) :
    raySquareHomotopy f a (s, 1) = base a := by
  have hr : sqRadius (s, 1) = 1 := sqRadius_eq_one_of_snd (by norm_num)
  rw [raySquareHomotopy_of_sqRadius_one f a hr]
  exact bdryMap_eq_top f hf a _
    (by change (2 * (1 : ℝ) - 1) / (sqRadius (s, 1) : ℝ) = 1; rw [hr]; norm_num)

private theorem raySquareHomotopy_zero_right [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ)) (a : Λ) (s : I) :
    raySquareHomotopy f a (s, 0) = scale (unitInterval.symm s, f apex) := by
  have hr : sqRadius (s, 0) = 1 := sqRadius_eq_one_of_snd (by norm_num)
  have hy : (sqProj (s, 0) (by rw [hr]; norm_num)).1.2 = -1 := by
    change (2 * (0 : ℝ) - 1) / (sqRadius (s, 0) : ℝ) = -1; rw [hr]; norm_num
  rw [raySquareHomotopy_of_sqRadius_one f a hr, bdryMap_eq_bot f a _ hy]
  congr 3; ext
  have hx : (sqProj (s, 0) (by rw [hr]; norm_num)).1.1 = 2 * (s : ℝ) - 1 := by
    change (2 * (s : ℝ) - 1) / (sqRadius (s, 0) : ℝ) = 2 * (s : ℝ) - 1; rw [hr]; norm_num
  rw [hx, show (2 * (s : ℝ) - 1 + 1) / 2 = (s : ℝ) by ring]
  exact clamp01_of_mem s.2.1 s.2.2

/-- Every continuous self-map of `DiscreteCone Λ` fixing every base point is homotopic to the
identity through maps preserving `baseSet Λ`. -/
theorem exists_pairHomotopy_id [Nonempty Λ]
    (f : C(DiscreteCone Λ, DiscreteCone Λ))
    (hf : ∀ a : Λ, f (base a) = base a) :
    ∃ H : f.Homotopy (ContinuousMap.id (DiscreteCone Λ)),
      ∀ t : I, Set.MapsTo (fun w ↦ H (t, w)) (baseSet Λ) (baseSet Λ) := by
  let Hfun : I × DiscreteCone Λ → DiscreteCone Λ := fun p ↦
    Quotient.liftOn p.2 (fun q : Λ × I ↦ raySquareHomotopy f q.1 (p.1, q.2)) (by
      rintro ⟨a, t⟩ ⟨b, r⟩ (⟨ht, hr⟩ | ⟨rfl, rfl⟩)
      · change t = 0 at ht; change r = 0 at hr
        subst ht; subst hr
        rw [raySquareHomotopy_zero_right, raySquareHomotopy_zero_right]
      · rfl)
  refine ⟨{
    toFun := Hfun
    continuous_toFun := continuous_prod_lift fun a ↦ continuous_raySquareHomotopy f hf a
    map_zero_left := fun w ↦ by
      induction w using ind with
      | h a t => exact raySquareHomotopy_zero_left f a t
    map_one_left := fun w ↦ by
      induction w using ind with
      | h a t => exact raySquareHomotopy_one_left f a t }, ?_⟩
  intro s w hw
  rcases hw with ⟨a, rfl⟩
  exact ⟨a, (raySquareHomotopy_one_right f hf a s).symm⟩

end DiscreteCone

/-! ### Cube boundary to Euclidean sphere homeomorphism -/

/-- A subset of a nonempty finite type belongs to the face ideal of the simplex boundary if and
only if it is not the entire vertex set. -/
theorem mem_faceIdeal_preSimplexBoundary_iff {ι : Type*} [Fintype ι] [Nonempty ι] {S : Set ι} :
    S ∈ (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset ι)).faceIdeal ↔
      S ≠ Set.univ := by
  classical
  have hfin : S = ((Set.toFinite S).toFinset : Set ι) := (Set.Finite.coe_toFinset _).symm
  rw [hfin, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff,
    PreAbstractSimplicialComplex.mem_simplexBoundary]
  constructor
  · rintro (h0 | ⟨_, hss⟩) huniv
    · have hsub : Classical.arbitrary ι ∈ ((Set.toFinite S).toFinset : Set ι) := by
        rw [huniv]; trivial
      have hmem : Classical.arbitrary ι ∈ (Set.toFinite S).toFinset :=
        Finset.mem_coe.mp hsub
      rw [h0] at hmem
      exact Finset.notMem_empty _ hmem
    · have heq : (Set.toFinite S).toFinset = Finset.univ := by
        ext i
        have hi : i ∈ ((Set.toFinite S).toFinset : Set ι) := by rw [huniv]; trivial
        simpa using hi
      exact hss.ne heq
  · intro hne
    by_cases h0 : (Set.toFinite S).toFinset = ∅
    · exact Or.inl h0
    · refine Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr h0,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ hne ?_⟩⟩
      rw [heq, Finset.coe_univ]

/-- The polyhedral product of `([-1, 1], {-1, 1})` over the simplex boundary on a nonempty finite
type `ι` is homeomorphic to the unit `ℓ∞`-sphere `Metric.sphere (0 : ι → ℝ) 1`. -/
noncomputable def polyhedralProductUnitIntervalBoundaryPreSimplexBoundaryHomeomorphPiSphere
    (ι : Type*) [Fintype ι] [Nonempty ι] :
    polyhedralProduct (fun _ : ι ↦ unitIntervalBoundary)
      (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset ι)).faceIdeal ≃ₜ
        Metric.sphere (0 : ι → ℝ) 1 where
  toFun x :=
    ⟨fun i ↦ (x.1 i : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hle : ‖fun i : ι ↦ (x.1 i : ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs, abs_le]
        exact (x.1 i).2
      have hmem := x.2
      rw [mem_polyhedralProduct_iff, mem_faceIdeal_preSimplexBoundary_iff] at hmem
      have hex : ∃ i : ι, x.1 i ∈ unitIntervalBoundary := by
        by_contra hall
        push Not at hall
        apply hmem
        ext i
        simp only [polyhedralSupport_def, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hall i
      obtain ⟨i, hi⟩ := hex
      have hge : 1 ≤ ‖fun j : ι ↦ (x.1 j : ℝ)‖ := by
        calc (1 : ℝ) = |(x.1 i : ℝ)| := by
              rcases mem_unitIntervalBoundary_iff.mp hi with h | h <;> simp [h]
          _ = ‖(x.1 i : ℝ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fun j : ι ↦ (x.1 j : ℝ)‖ := norm_le_pi_norm (fun j ↦ (x.1 j : ℝ)) i
      exact le_antisymm hle hge⟩
  invFun y :=
    ⟨fun i ↦ ⟨y.1 i, abs_le.mp (by
        have h := norm_le_pi_norm y.1 i
        rw [Real.norm_eq_abs] at h
        have hy : ‖y.1‖ = 1 := by
          have hy' := y.2
          rw [Metric.mem_sphere, dist_zero_right] at hy'
          exact hy'
        linarith)⟩, by
      rw [mem_polyhedralProduct_iff, mem_faceIdeal_preSimplexBoundary_iff]
      have hy : ‖y.1‖ = 1 := by
        have hy' := y.2
        rw [Metric.mem_sphere, dist_zero_right] at hy'
        exact hy'
      have hsup : Finset.univ.sup (fun i : ι ↦ ‖y.1 i‖₊) = 1 := by
        have h : ((Finset.univ.sup (fun i : ι ↦ ‖y.1 i‖₊) : NNReal) : ℝ) = 1 := by
          rw [← Pi.norm_def]
          exact hy
        exact NNReal.coe_eq_one.mp h
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i : ι ↦ ‖y.1 i‖₊)
      have habs : |y.1 i| = 1 := by
        have hnn : (‖y.1 i‖₊ : ℝ) = 1 := by rw [← hi, hsup]; rfl
        simpa [Real.norm_eq_abs] using hnn
      intro huniv
      have hi_mem : i ∈ polyhedralSupport (fun _ : ι ↦ unitIntervalBoundary)
          (fun j ↦ ⟨y.1 j, abs_le.mp (by
            have h := norm_le_pi_norm y.1 j; rw [Real.norm_eq_abs] at h; linarith)⟩) := by
        rw [huniv]; trivial
      rw [polyhedralSupport_def] at hi_mem
      apply hi_mem
      rw [mem_unitIntervalBoundary_iff]
      rcases eq_or_eq_neg_of_abs_eq habs with h | h
      · exact Or.inr h
      · exact Or.inl h⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl
  continuous_toFun :=
    (continuous_pi fun i ↦
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The polyhedral product of `([-1, 1], {-1, 1})` over the simplex boundary on a nonempty finite
type `ι` is homeomorphic to the Euclidean unit sphere in `EuclideanSpace ℝ ι`. -/
noncomputable def polyhedralProductUnitIntervalBoundaryPreSimplexBoundaryHomeomorphSphere
    (ι : Type*) [Fintype ι] [Nonempty ι] :
    polyhedralProduct (fun _ : ι ↦ unitIntervalBoundary)
      (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset ι)).faceIdeal ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
  (polyhedralProductUnitIntervalBoundaryPreSimplexBoundaryHomeomorphPiSphere ι).trans
    (TauCeti.sphereHomeomorphOfFinrankEq (by rw [Module.finrank_pi, finrank_euclideanSpace]))

/-- The polyhedral product of `([-1, 1], {-1, 1})` over
`AbstractSimplicialComplex.simplexBoundaryUniv (Fin k)` is homeomorphic to the Euclidean unit
sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1` whenever `Fin k` is nontrivial
(equivalently, `2 ≤ k`). -/
noncomputable def polyhedralProductUnitIntervalBoundarySimplexBoundaryHomeomorphSphere
    (k : ℕ) [Nontrivial (Fin k)] :
    polyhedralProduct (fun _ : Fin k ↦ unitIntervalBoundary)
      (AbstractSimplicialComplex.simplexBoundaryUniv (Fin k)).faceIdeal ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  polyhedralProductUnitIntervalBoundaryPreSimplexBoundaryHomeomorphSphere (Fin k)

end PaperLib.TopologicalSpace
