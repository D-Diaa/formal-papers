module

public import PaperLib.Geometry.Incidence.Buekenhout.Basic
public import PaperLib.Geometry.Incidence.Buekenhout.ColoringAut
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Correlations and Automorphisms of Buekenhout Pregeometries

This module develops the group theory of correlations, type-preserving automorphisms, induced type
permutations, colorblind isomorphism transport, and explicit automorphism groups for Buekenhout
pregeometries and incidence geometries.

For a `PaperLib.Buekenhout.Pregeometry X I`, a *correlation* (`Pregeometry.Correlation`) is an
incidence-graph automorphism preserving and reflecting equality of types
(`PaperLib.SimpleGraph.Coloring.colorblindAut Γ.coloring`), and a *type-preserving automorphism*
(`Pregeometry.autSubgroup`) is a correlation fixing the type of every element
(`PaperLib.SimpleGraph.Coloring.colorAut Γ.coloring`). Type-preserving automorphisms form a normal
subgroup of the correlation group; when `Γ.typeOf` is surjective (in particular, for every
incidence structure), `autSubgroup` is the kernel of the induced type-permutation homomorphism into
`Equiv.Perm I`, so its index divides `(Fintype.card I)!` for finite `I`.

## Main declarations

* `PaperLib.Buekenhout.Pregeometry.corSubgroup`, `PaperLib.Buekenhout.Pregeometry.Correlation`,
  `PaperLib.Buekenhout.Pregeometry.corPermSubgroup`,
  `PaperLib.Buekenhout.Pregeometry.correlationEquivPermSubtype`:
  correlation subgroup, correlation type, raw element-permutation subgroup, and multiplicative
  equivalence with Buekenhout's bijection characterization.
* `PaperLib.Buekenhout.Pregeometry.autSubgroup`,
  `PaperLib.Buekenhout.Pregeometry.instNormalAutSubgroup`,
  `PaperLib.Buekenhout.Pregeometry.autPermSubgroup`,
  `PaperLib.Buekenhout.Pregeometry.autSubgroupEquivPermSubtype`:
  normal subgroup of type-preserving automorphisms and element-permutation equivalence.
* `PaperLib.Buekenhout.Pregeometry.typePerm`, `PaperLib.Buekenhout.Pregeometry.typePermHom`,
  `PaperLib.Buekenhout.Pregeometry.ker_typePermHom`,
  `PaperLib.Buekenhout.Pregeometry.index_autSubgroup_dvd_factorial`:
  induced type permutations, kernel characterization of `autSubgroup`, and Lagrange index
  divisibility.
* `PaperLib.Buekenhout.Pregeometry.elemDegree_correlation`,
  `PaperLib.Buekenhout.Pregeometry.isFlag_image_correlation_iff`,
  `PaperLib.Buekenhout.Pregeometry.isChamber_image_correlation_iff`,
  `PaperLib.Buekenhout.Pregeometry.image_typeFiber_correlation`,
  `PaperLib.Buekenhout.Pregeometry.corCongr`,
  `PaperLib.Buekenhout.Pregeometry.map_autSubgroup_corCongr`,
  `PaperLib.Buekenhout.Pregeometry.isIncidenceStructure_iff_of_iso`,
  `PaperLib.Buekenhout.Pregeometry.isIncidenceGeometry_iff_of_iso`,
  `PaperLib.Buekenhout.Pregeometry.isoTypeEquiv`:
  preservation of degrees, flags, chambers, and type fibers, together with transport of correlation
  groups, incidence structures, and incidence geometries across colorblind isomorphisms.
* `PaperLib.Buekenhout.Pregeometry.instSubsingletonPointCorrelation`,
  `PaperLib.Buekenhout.Pregeometry.autSubgroup_point`,
  `PaperLib.Buekenhout.Pregeometry.simplexCorEquivPerm`,
  `PaperLib.Buekenhout.Pregeometry.autSubgroup_simplex`,
  `PaperLib.Buekenhout.Pregeometry.completeMultipartiteFiberAutEquiv`,
  `PaperLib.Buekenhout.Pregeometry.completeMultipartiteFiberAutHom`,
  `PaperLib.Buekenhout.Pregeometry.completeMultipartiteTypeCorHom`,
  `PaperLib.Buekenhout.Pregeometry.completeMultipartiteCorEquiv`,
  `PaperLib.Buekenhout.Pregeometry.nontrivial_autSubgroup_completeMultipartite_fin_two`,
  `PaperLib.Buekenhout.Pregeometry.not_surjective_typePermHom_threePath`:
  explicit correlation and automorphism groups on `point`, `simplex`, `completeMultipartite`, and
  non-surjectivity of `typePermHom` on `threePath`.

## References

* F. Buekenhout, *Diagrams for geometries and groups*, J. Combin. Theory Ser. A **27** (1979),
  121–151, DOI `10.1016/0097-3165(79)90041-4`.
* F. Buekenhout and A. M. Cohen, *Diagram Geometry*, Springer-Verlag, Berlin, 2013,
  DOI `10.1007/978-3-642-34453-4`.
* A. Pasini, *Diagram Geometries*, Oxford University Press, 1994,
  DOI `10.1093/oso/9780198534976.001.0001`.
-/

public section

namespace PaperLib.Buekenhout

open PaperLib.SimpleGraph

namespace Pregeometry

/-! ### 1. Correlations, type-preserving automorphisms, and type permutations -/

section CorrelationsAndAutomorphisms

variable {X I : Type*} (Γ : Pregeometry X I)

/-- The correlation subgroup of a pregeometry `Γ`, realized inside the incidence-graph automorphism
group `Γ.graph ≃g Γ.graph` as the subgroup of colorblind automorphisms of `Γ.coloring`. -/
@[expose]
def corSubgroup : Subgroup (Γ.graph ≃g Γ.graph) :=
  Coloring.colorblindAut Γ.coloring

/-- Definitional unfolding of `Pregeometry.corSubgroup`. -/
theorem corSubgroup_def : Γ.corSubgroup = Coloring.colorblindAut Γ.coloring := rfl

@[grind =]
theorem mem_corSubgroup_iff {f : Γ.graph ≃g Γ.graph} :
    f ∈ Γ.corSubgroup ↔ ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ.typeOf (f x) = Γ.typeOf (f y) := by
  rw [corSubgroup_def, Coloring.mem_colorblindAut_iff, Coloring.isColorblind_iff]
  rfl

@[simp]
theorem corSubgroup_mk (G : SimpleGraph X) (c : G.Coloring I) :
    (Pregeometry.mk G c).corSubgroup = Coloring.colorblindAut c := rfl

/-- The type of correlations of a pregeometry `Γ`, i.e., elements of `Γ.corSubgroup`. -/
abbrev Correlation : Type _ := ↥Γ.corSubgroup

namespace Correlation

variable {Γ}

/-- Two correlations of `Γ` are equal when they agree pointwise on `X`. -/
@[ext]
theorem ext {f g : Γ.Correlation} (h : ∀ x : X, f.1 x = g.1 x) : f = g :=
  Subtype.ext <| RelIso.ext h

@[simp]
theorem one_apply (x : X) : (1 : Γ.Correlation).1 x = x := rfl

@[simp]
theorem mul_apply (f g : Γ.Correlation) (x : X) : (f * g).1 x = f.1 (g.1 x) := rfl

/-- Applying the inverse of a correlation undoes the correlation. -/
theorem inv_apply_self (f : Γ.Correlation) (x : X) : f⁻¹.1 (f.1 x) = x :=
  f.1.symm_apply_apply x

/-- Applying a correlation undoes its inverse. -/
theorem apply_inv_self (f : Γ.Correlation) (x : X) : f.1 (f⁻¹.1 x) = x :=
  f.1.apply_symm_apply x

/-- Every correlation preserves and reflects element incidence. -/
theorem inc_iff (f : Γ.Correlation) {x y : X} : Γ.Inc (f.1 x) (f.1 y) ↔ Γ.Inc x y := by
  simp only [Γ.inc_iff_adj, f.1.map_adj_iff]

@[simp, grind =]
theorem typeOf_eq_iff (f : Γ.Correlation) {x y : X} :
    Γ.typeOf (f.1 x) = Γ.typeOf (f.1 y) ↔ Γ.typeOf x = Γ.typeOf y :=
  ((Γ.mem_corSubgroup_iff.mp f.2) x y).symm

end Correlation

/-- The subgroup of permutations `f : Equiv.Perm X` preserving and reflecting both incidence and
type equality in `Γ`. -/
def corPermSubgroup : Subgroup (Equiv.Perm X) where
  carrier :=
    { f : Equiv.Perm X |
      (∀ x y : X, Γ.Inc x y ↔ Γ.Inc (f x) (f y)) ∧
        (∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ.typeOf (f x) = Γ.typeOf (f y)) }
  one_mem' := ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨fun x y ↦ (hg.1 x y).trans (hf.1 (g x) (g y)),
      fun x y ↦ (hg.2 x y).trans (hf.2 (g x) (g y))⟩
  inv_mem' {f} hf :=
    ⟨fun x y ↦ by simpa using (hf.1 (f⁻¹ x) (f⁻¹ y)).symm,
      fun x y ↦ by simpa using (hf.2 (f⁻¹ x) (f⁻¹ y)).symm⟩

@[grind =]
theorem mem_corPermSubgroup_iff {f : Equiv.Perm X} :
    f ∈ Γ.corPermSubgroup ↔
      (∀ x y : X, Γ.Inc x y ↔ Γ.Inc (f x) (f y)) ∧
        (∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ.typeOf (f x) = Γ.typeOf (f y)) := by
  rfl

/-- Multiplicative equivalence identifying `Γ.Correlation` with the subgroup of permutations of `X`
preserving and reflecting both incidence and type equality. -/
def correlationEquivPermSubtype : Γ.Correlation ≃* Γ.corPermSubgroup where
  toFun f :=
    ⟨f.1.toEquiv,
      ⟨fun _ _ ↦ (Correlation.inc_iff f).symm,
        fun _ _ ↦ (Correlation.typeOf_eq_iff f).symm⟩⟩
  invFun g :=
    ⟨{ toEquiv := g.1
       map_rel_iff' := by
         intro x y
         simpa only [← Γ.inc_iff_adj] using (g.2.1 x y).symm },
      Γ.mem_corSubgroup_iff.mpr g.2.2⟩
  left_inv _ := Correlation.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl

@[simp]
theorem correlationEquivPermSubtype_apply (f : Γ.Correlation) (x : X) :
    (Γ.correlationEquivPermSubtype f).1 x = f.1 x := by
  rfl

@[simp]
theorem correlationEquivPermSubtype_symm_apply (g : Γ.corPermSubgroup) (x : X) :
    (Γ.correlationEquivPermSubtype.symm g).1 x = g.1 x := by
  rfl

/-- The subgroup of type-preserving automorphisms of `Γ` inside `Γ.Correlation`, defined as the
color-preserving automorphism subgroup `Coloring.colorAut Γ.coloring`. -/
@[expose]
def autSubgroup : Subgroup Γ.Correlation :=
  Coloring.colorAut Γ.coloring

/-- Definitional unfolding of `Pregeometry.autSubgroup`. -/
theorem autSubgroup_def : Γ.autSubgroup = Coloring.colorAut Γ.coloring := rfl

@[grind =]
theorem mem_autSubgroup_iff {f : Γ.Correlation} :
    f ∈ Γ.autSubgroup ↔ ∀ x : X, Γ.typeOf (f.1 x) = Γ.typeOf x :=
  Iff.rfl

@[simp]
theorem autSubgroup_mk (G : SimpleGraph X) (c : G.Coloring I) :
    (Pregeometry.mk G c).autSubgroup = Coloring.colorAut c := rfl

/-- The subgroup of permutations `f : Equiv.Perm X` preserving and reflecting incidence and fixing
the type of every element. -/
def autPermSubgroup : Subgroup (Equiv.Perm X) where
  carrier :=
    { f : Equiv.Perm X |
      (∀ x y : X, Γ.Inc x y ↔ Γ.Inc (f x) (f y)) ∧
        ∀ x : X, Γ.typeOf (f x) = Γ.typeOf x }
  one_mem' := ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨fun x y ↦ (hg.1 x y).trans (hf.1 (g x) (g y)),
      fun x ↦ (hf.2 (g x)).trans (hg.2 x)⟩
  inv_mem' {f} hf :=
    ⟨fun x y ↦ by simpa using (hf.1 (f⁻¹ x) (f⁻¹ y)).symm,
      fun x ↦ by
        have hx := hf.2 (f⁻¹ x)
        simpa using hx.symm⟩

@[grind =]
theorem mem_autPermSubgroup_iff {f : Equiv.Perm X} :
    f ∈ Γ.autPermSubgroup ↔
      (∀ x y : X, Γ.Inc x y ↔ Γ.Inc (f x) (f y)) ∧
        ∀ x : X, Γ.typeOf (f x) = Γ.typeOf x := by
  rfl

/-- Multiplicative equivalence identifying `Γ.autSubgroup` with `Γ.autPermSubgroup`. -/
def autSubgroupEquivPermSubtype : Γ.autSubgroup ≃* Γ.autPermSubgroup where
  toFun f :=
    ⟨f.1.1.toEquiv,
      ⟨fun _ _ ↦ (Correlation.inc_iff f.1).symm, Γ.mem_autSubgroup_iff.mp f.2⟩⟩
  invFun g :=
    ⟨⟨{ toEquiv := g.1
        map_rel_iff' := by
          intro x y
          simpa only [← Γ.inc_iff_adj] using (g.2.1 x y).symm },
        Γ.mem_corSubgroup_iff.mpr fun x y ↦ by simp [g.2.2 x, g.2.2 y]⟩,
      Γ.mem_autSubgroup_iff.mpr g.2.2⟩
  left_inv _ := Subtype.ext <| Correlation.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl

@[simp]
theorem autSubgroupEquivPermSubtype_apply (f : Γ.autSubgroup) (x : X) :
    (Γ.autSubgroupEquivPermSubtype f).1 x = f.1.1 x := by
  rfl

@[simp]
theorem autSubgroupEquivPermSubtype_symm_apply (g : Γ.autPermSubgroup) (x : X) :
    (Γ.autSubgroupEquivPermSubtype.symm g).1.1 x = g.1 x := by
  rfl

/-- The type-preserving automorphism subgroup `Γ.autSubgroup` is normal in `Γ.Correlation`. -/
instance instNormalAutSubgroup : Γ.autSubgroup.Normal :=
  Coloring.instNormalColorAut Γ.coloring

/-- When `Γ.typeOf` is surjective, each correlation `f : Γ.Correlation` induces a unique permutation
of `I` sending `Γ.typeOf x` to `Γ.typeOf (f.1 x)` for every `x : X`. -/
noncomputable def typePerm (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation) :
    Equiv.Perm I :=
  Coloring.typePerm Γ.coloring ht f

/-- Definitional unfolding of `Pregeometry.typePerm`. -/
theorem typePerm_def (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation) :
    Γ.typePerm ht f = Coloring.typePerm Γ.coloring ht f := by
  rfl

@[simp, grind =]
theorem typePerm_typeOf (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation) (x : X) :
    Γ.typePerm ht f (Γ.typeOf x) = Γ.typeOf (f.1 x) :=
  Coloring.typePerm_apply_color Γ.coloring ht f x

/-- Uniqueness characterization of the induced type permutation `Γ.typePerm ht f`. -/
theorem typePerm_eq_iff (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation)
    (σ : Equiv.Perm I) :
    Γ.typePerm ht f = σ ↔ ∀ x : X, σ (Γ.typeOf x) = Γ.typeOf (f.1 x) :=
  Coloring.typePerm_eq_iff Γ.coloring ht f σ

/-- When `Γ.typeOf` is surjective, the induced action of correlations on types is a group
homomorphism `Γ.Correlation →* Equiv.Perm I`. -/
noncomputable def typePermHom (ht : Function.Surjective Γ.typeOf) :
    Γ.Correlation →* Equiv.Perm I :=
  Coloring.typePermHom Γ.coloring ht

/-- Definitional unfolding of `Pregeometry.typePermHom`. -/
theorem typePermHom_def (ht : Function.Surjective Γ.typeOf) :
    Γ.typePermHom ht = Coloring.typePermHom Γ.coloring ht := by
  rfl

@[simp, grind =]
theorem typePermHom_apply (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation) :
    Γ.typePermHom ht f = Γ.typePerm ht f := by
  rw [typePermHom_def, typePerm_def]
  exact Coloring.typePermHom_apply Γ.coloring ht f

/-- When `Γ.typeOf` is surjective, a correlation lies in `Γ.autSubgroup` if and only if its induced
type permutation is trivial. -/
theorem mem_autSubgroup_iff_typePerm_eq_one (ht : Function.Surjective Γ.typeOf)
    {f : Γ.Correlation} :
    f ∈ Γ.autSubgroup ↔ Γ.typePerm ht f = 1 :=
  Coloring.mem_colorAut_iff_typePerm_eq_one Γ.coloring ht

/-- When `Γ.typeOf` is surjective, `Γ.autSubgroup` is the kernel of `Γ.typePermHom ht`. -/
theorem ker_typePermHom (ht : Function.Surjective Γ.typeOf) :
    (Γ.typePermHom ht).ker = Γ.autSubgroup :=
  Coloring.ker_typePermHom Γ.coloring ht

/-- For a finite type set `I` and surjective `Γ.typeOf`, the index of `Γ.autSubgroup` in
`Γ.Correlation` divides `(Fintype.card I)!`. -/
theorem index_autSubgroup_dvd_factorial [Fintype I] (ht : Function.Surjective Γ.typeOf) :
    Γ.autSubgroup.index ∣ Nat.factorial (Fintype.card I) :=
  Coloring.index_colorAut_dvd_factorial Γ.coloring ht

end CorrelationsAndAutomorphisms

/-! ### 2. Preservation of geometric invariants and colorblind isomorphism transport -/

section InvariantsAndTransport

variable {X I : Type*} (Γ : Pregeometry X I)

/-- Every correlation preserves the element degree of every element. -/
@[simp]
theorem elemDegree_correlation (f : Γ.Correlation) (x : X) :
    Γ.elemDegree (f.1 x) = Γ.elemDegree x := by
  rw [Γ.elemDegree_eq_natCard_neighborSet, Γ.elemDegree_eq_natCard_neighborSet]
  exact Coloring.natCard_neighborSet_colorblindAut Γ.coloring f x

/-- A subset `F : Set X` has the same `Set.ncard` as its image under a correlation. -/
theorem ncard_image_correlation (f : Γ.Correlation) (F : Set X) :
    (f.1 '' F).ncard = F.ncard :=
  Set.ncard_image_of_injective F f.1.injective

@[simp high]
theorem isFlag_image_correlation_iff (f : Γ.Correlation) {F : Set X} :
    Γ.IsFlag (f.1 '' F) ↔ Γ.IsFlag F := by
  rw [Γ.isFlag_iff_isClique, Γ.isFlag_iff_isClique]
  exact Coloring.isClique_image_colorblindAut Γ.coloring f F

/-- The image of a flag under a correlation is a flag. -/
theorem isFlag_image_correlation (f : Γ.Correlation) {F : Set X} (hF : Γ.IsFlag F) :
    Γ.IsFlag (f.1 '' F) :=
  (Γ.isFlag_image_correlation_iff f).mpr hF

@[simp high]
theorem isChamber_image_correlation_iff (f : Γ.Correlation) {C : Set X} :
    Γ.IsChamber (f.1 '' C) ↔ Γ.IsChamber C := by
  have himp : ∀ (g : Γ.Correlation) (S : Set X), Γ.IsChamber S → Γ.IsChamber (g.1 '' S) := by
    intro g S hS
    obtain ⟨hF, himg⟩ := Γ.isChamber_iff.mp hS
    have ht : Function.Surjective Γ.typeOf := fun i ↦ by
      obtain ⟨x, -, hx⟩ := himg ▸ Set.mem_univ i
      exact ⟨x, hx⟩
    rw [Γ.isChamber_iff]
    refine ⟨(Γ.isFlag_image_correlation_iff g).mpr hF, ?_⟩
    ext i
    simp only [Set.mem_univ, iff_true, Set.mem_image, exists_exists_and_eq_and]
    obtain ⟨x, hxS, hx⟩ := himg ▸ Set.mem_univ ((Γ.typePerm ht g).symm i)
    refine ⟨x, hxS, ?_⟩
    rw [← Γ.typePerm_typeOf ht g x, hx, (Γ.typePerm ht g).apply_symm_apply]
  refine ⟨fun h ↦ ?_, himp f C⟩
  simpa [Set.image_image] using himp f⁻¹ (f.1 '' C) h

/-- The image of a chamber under a correlation is a chamber. -/
theorem isChamber_image_correlation (f : Γ.Correlation) {C : Set X} (hC : Γ.IsChamber C) :
    Γ.IsChamber (f.1 '' C) :=
  (Γ.isChamber_image_correlation_iff f).mpr hC

/-- Every correlation `f` restricts to a bijection from the type fiber of `Γ.typeOf x` onto the
type fiber of `Γ.typeOf (f.1 x)`. -/
def typeFiberEquivCorrelation (f : Γ.Correlation) (x : X) :
    Γ.typeFiber (Γ.typeOf x) ≃ Γ.typeFiber (Γ.typeOf (f.1 x)) where
  toFun y := ⟨f.1 y.1, (Correlation.typeOf_eq_iff f).mpr y.2⟩
  invFun z :=
    ⟨f⁻¹.1 z.1, by
      have hz : Γ.typeOf z.1 = Γ.typeOf (f.1 x) := z.2
      have hinv := (Correlation.typeOf_eq_iff f⁻¹).mpr hz
      simpa using hinv⟩
  left_inv y := Subtype.ext <| Correlation.inv_apply_self f y.1
  right_inv z := Subtype.ext <| Correlation.apply_inv_self f z.1

@[simp]
theorem typeFiberEquivCorrelation_apply (f : Γ.Correlation) (x : X)
    (y : Γ.typeFiber (Γ.typeOf x)) :
    (Γ.typeFiberEquivCorrelation f x y).1 = f.1 y.1 := by
  rfl

@[simp]
theorem typeFiberEquivCorrelation_symm_apply (f : Γ.Correlation) (x : X)
    (z : Γ.typeFiber (Γ.typeOf (f.1 x))) :
    ((Γ.typeFiberEquivCorrelation f x).symm z).1 = f⁻¹.1 z.1 := by
  rfl

/-- When `Γ.typeOf` is surjective, a correlation `f` maps `Γ.typeFiber i` onto
`Γ.typeFiber (Γ.typePerm ht f i)`. -/
theorem image_typeFiber_correlation (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation)
    (i : I) :
    f.1 '' Γ.typeFiber i = Γ.typeFiber (Γ.typePerm ht f i) := by
  rw [Γ.typeFiber_eq_colorClass, Γ.typeFiber_eq_colorClass, Γ.typePerm_def]
  exact Coloring.image_colorClass_typePerm Γ.coloring ht f i

/-- Every correlation preserves the `Set.ncard` of type fibers up to `Γ.typePerm`. -/
theorem ncard_typeFiber_typePerm (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation)
    (i : I) :
    (Γ.typeFiber (Γ.typePerm ht f i)).ncard = (Γ.typeFiber i).ncard := by
  rw [Γ.typeFiber_eq_colorClass, Γ.typeFiber_eq_colorClass, Γ.typePerm_def]
  exact Coloring.ncard_colorClass_typePerm Γ.coloring ht f i

/-- Every correlation preserves the `Nat.card` of type fibers up to `Γ.typePerm`. -/
theorem natCard_typeFiber_typePerm (ht : Function.Surjective Γ.typeOf) (f : Γ.Correlation)
    (i : I) :
    Nat.card (Γ.typeFiber (Γ.typePerm ht f i)) = Nat.card (Γ.typeFiber i) := by
  rw [Γ.typeFiber_eq_colorClass, Γ.typeFiber_eq_colorClass, Γ.typePerm_def]
  exact Coloring.natCard_colorClass_typePerm Γ.coloring ht f i

/-- Every type-preserving automorphism maps each type fiber onto itself. -/
theorem image_typeFiber_of_mem_autSubgroup {g : Γ.Correlation} (hg : g ∈ Γ.autSubgroup)
    (i : I) :
    g.1 '' Γ.typeFiber i = Γ.typeFiber i := by
  ext y
  simp only [Set.mem_image, mem_typeFiber_iff]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    exact Γ.mem_autSubgroup_iff.mp hg x
  · intro hy
    refine ⟨g⁻¹.1 y, ?_, Correlation.apply_inv_self g y⟩
    have hinv := Γ.mem_autSubgroup_iff.mp (Γ.autSubgroup.inv_mem hg) y
    exact hinv.trans hy

end InvariantsAndTransport

section ColorblindTransport

variable {X I X' I' : Type*} (Γ : Pregeometry X I) (Γ' : Pregeometry X' I')

/-- Conjugation along a colorblind incidence-graph isomorphism `e : Γ.graph ≃g Γ'.graph` induces a
group isomorphism `Γ.Correlation ≃* Γ'.Correlation`. -/
def corCongr (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y)) :
    Γ.Correlation ≃* Γ'.Correlation :=
  Coloring.colorblindAutCongr Γ.coloring Γ'.coloring e he

/-- Definitional unfolding of `Pregeometry.corCongr`. -/
theorem corCongr_def (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y)) :
    Γ.corCongr Γ' e he = Coloring.colorblindAutCongr Γ.coloring Γ'.coloring e he := by
  rfl

@[simp]
theorem corCongr_apply (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y))
    (f : Γ.Correlation) (y : X') :
    (Γ.corCongr Γ' e he f).1 y = e (f.1 (e.symm y)) := by
  rw [corCongr_def]
  exact Coloring.colorblindAutCongr_apply Γ.coloring Γ'.coloring e he f y

@[simp]
theorem corCongr_symm_apply (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y))
    (g : Γ'.Correlation) (x : X) :
    ((Γ.corCongr Γ' e he).symm g).1 x = e.symm (g.1 (e x)) := by
  rw [corCongr_def]
  exact Coloring.colorblindAutCongr_symm_apply Γ.coloring Γ'.coloring e he g x

/-- Transport along `Γ.corCongr Γ' e he` carries `Γ.autSubgroup` onto `Γ'.autSubgroup`. -/
theorem map_autSubgroup_corCongr (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y)) :
    Γ.autSubgroup.map (Γ.corCongr Γ' e he).toMonoidHom = Γ'.autSubgroup :=
  Coloring.map_colorAut_colorblindAutCongr Γ.coloring Γ'.coloring e he

/-- Incidence-graph isomorphisms preserve and reflect flags. -/
theorem isFlag_image_iso_iff (e : Γ.graph ≃g Γ'.graph) {F : Set X} :
    Γ'.IsFlag (e '' F) ↔ Γ.IsFlag F := by
  rw [Γ'.isFlag_iff_isClique, Γ.isFlag_iff_isClique]
  refine ⟨fun h a ha b hb hab ↦ ?_, ?_⟩
  · rw [← e.map_adj_iff]
    exact h (Set.mem_image_of_mem e ha) (Set.mem_image_of_mem e hb) (e.injective.ne hab)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [e.map_adj_iff]
    exact h ha hb (ne_of_apply_ne e hab)

/-- Given an incidence-graph isomorphism `e : Γ.graph ≃g Γ'.graph` and a type equivalence
`e_I : I ≃ I'` intertwining `typeOf`, chambers are preserved and reflected under `e`. -/
theorem isChamber_image_iso_iff (e : Γ.graph ≃g Γ'.graph) (e_I : I ≃ I')
    (he_I : ∀ x : X, Γ'.typeOf (e x) = e_I (Γ.typeOf x)) {C : Set X} :
    Γ'.IsChamber (e '' C) ↔ Γ.IsChamber C := by
  rw [Γ'.isChamber_iff, Γ.isChamber_iff, Γ.isFlag_image_iso_iff Γ' e]
  refine and_congr Iff.rfl ?_
  have himg : Γ'.typeOf '' (e '' C) = e_I '' (Γ.typeOf '' C) := by
    ext i'
    simp only [Set.mem_image, exists_exists_and_eq_and, he_I]
  rw [himg]
  constructor
  · intro h
    ext i
    simp only [Set.mem_univ, iff_true]
    have hi' : e_I i ∈ e_I '' (Γ.typeOf '' C) := h ▸ Set.mem_univ (e_I i)
    obtain ⟨j, hj, hje⟩ := hi'
    rwa [← e_I.injective hje]
  · intro h
    rw [h, Set.image_univ_of_surjective e_I.surjective]

/-- Given `e : Γ.graph ≃g Γ'.graph` and `e_I : I ≃ I'` intertwining `typeOf`, `Γ` is an incidence
structure if and only if `Γ'` is an incidence structure. -/
theorem isIncidenceStructure_iff_of_iso (e : Γ.graph ≃g Γ'.graph) (e_I : I ≃ I')
    (he_I : ∀ x : X, Γ'.typeOf (e x) = e_I (Γ.typeOf x)) :
    Γ.IsIncidenceStructure ↔ Γ'.IsIncidenceStructure := by
  rw [Γ.isIncidenceStructure_iff, Γ'.isIncidenceStructure_iff]
  refine and_congr e.toEquiv.nonempty_congr ⟨fun ht i' ↦ ?_, fun ht' i ↦ ?_⟩
  · obtain ⟨x, hx⟩ := ht (e_I.symm i')
    exact ⟨e x, (he_I x).trans <| (congrArg e_I hx).trans (e_I.apply_symm_apply i')⟩
  · obtain ⟨x', hx'⟩ := ht' (e_I i)
    refine ⟨e.symm x', e_I.injective ?_⟩
    rw [← he_I (e.symm x'), e.apply_symm_apply, hx']

/-- Given `e : Γ.graph ≃g Γ'.graph` and `e_I : I ≃ I'` intertwining `typeOf`, `Γ` is an incidence
geometry if and only if `Γ'` is an incidence geometry. -/
theorem isIncidenceGeometry_iff_of_iso (e : Γ.graph ≃g Γ'.graph) (e_I : I ≃ I')
    (he_I : ∀ x : X, Γ'.typeOf (e x) = e_I (Γ.typeOf x)) :
    Γ.IsIncidenceGeometry ↔ Γ'.IsIncidenceGeometry := by
  rw [Γ.isIncidenceGeometry_iff, Γ'.isIncidenceGeometry_iff]
  refine and_congr (Γ.isIncidenceStructure_iff_of_iso Γ' e e_I he_I) ⟨fun h F' hF' ↦ ?_,
    fun h' F hF ↦ ?_⟩
  · have hpre : Γ.IsFlag (e.symm '' F') := by
      rw [← Γ.isFlag_image_iso_iff Γ' e]
      simpa [Set.image_image] using hF'
    obtain ⟨C, hsub, hC⟩ := h (e.symm '' F') hpre
    refine ⟨e '' C, ?_, (Γ.isChamber_image_iso_iff Γ' e e_I he_I).mpr hC⟩
    intro y' hy'
    exact ⟨e.symm y', hsub ⟨y', hy', rfl⟩, e.apply_symm_apply y'⟩
  · obtain ⟨C', hsub', hC'⟩ := h' (e '' F) ((Γ.isFlag_image_iso_iff Γ' e).mpr hF)
    have himg : e '' (e.symm '' C') = C' := by
      ext y'
      simp
    have hC : Γ.IsChamber (e.symm '' C') :=
      (Γ.isChamber_image_iso_iff Γ' e e_I he_I).mp (by rwa [himg])
    refine ⟨e.symm '' C', ?_, hC⟩
    intro x hx
    exact ⟨e x, hsub' ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- When `Γ.typeOf` and `Γ'.typeOf` are both surjective, a colorblind incidence-graph isomorphism
`e : Γ.graph ≃g Γ'.graph` induces a unique type equivalence `I ≃ I'` intertwining `typeOf`. -/
noncomputable def isoTypeEquiv (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y))
    (ht : Function.Surjective Γ.typeOf) (ht' : Function.Surjective Γ'.typeOf) :
    I ≃ I' where
  toFun i := Γ'.typeOf (e (ht i).choose)
  invFun i' := Γ.typeOf (e.symm (ht' i').choose)
  left_inv i := by
    obtain ⟨x, rfl⟩ := ht i
    dsimp only
    have hx : Γ'.typeOf (e (ht (Γ.typeOf x)).choose) = Γ'.typeOf (e x) :=
      (he _ x).mp (ht (Γ.typeOf x)).choose_spec
    rw [hx]
    have hy' : Γ'.typeOf (e (e.symm (ht' (Γ'.typeOf (e x))).choose)) = Γ'.typeOf (e x) := by
      simpa using (ht' (Γ'.typeOf (e x))).choose_spec
    exact (he _ x).mpr hy'
  right_inv i' := by
    obtain ⟨x', rfl⟩ := ht' i'
    dsimp only
    set y := e.symm (ht' (Γ'.typeOf x')).choose
    have hy : Γ'.typeOf (e (ht (Γ.typeOf y)).choose) = Γ'.typeOf (e y) :=
      (he _ y).mp (ht (Γ.typeOf y)).choose_spec
    rw [hy]
    simpa [y] using (ht' (Γ'.typeOf x')).choose_spec

@[simp, grind =]
theorem isoTypeEquiv_typeOf (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y))
    (ht : Function.Surjective Γ.typeOf) (ht' : Function.Surjective Γ'.typeOf) (x : X) :
    Γ.isoTypeEquiv Γ' e he ht ht' (Γ.typeOf x) = Γ'.typeOf (e x) := by
  exact (he _ x).mp (ht (Γ.typeOf x)).choose_spec

/-- Uniqueness characterization of `Pregeometry.isoTypeEquiv`. -/
theorem isoTypeEquiv_eq_iff (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y))
    (ht : Function.Surjective Γ.typeOf) (ht' : Function.Surjective Γ'.typeOf) (e_I : I ≃ I') :
    Γ.isoTypeEquiv Γ' e he ht ht' = e_I ↔ ∀ x : X, e_I (Γ.typeOf x) = Γ'.typeOf (e x) := by
  refine ⟨?_, fun h ↦ Equiv.ext fun i ↦ ?_⟩
  · rintro rfl x
    exact Γ.isoTypeEquiv_typeOf Γ' e he ht ht' x
  · obtain ⟨x, rfl⟩ := ht i
    rw [Γ.isoTypeEquiv_typeOf Γ' e he ht ht' x, h x]

private noncomputable def rangeTypeEquiv (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y)) :
    Set.range Γ.typeOf ≃ Set.range Γ'.typeOf where
  toFun u := ⟨Γ'.typeOf (e u.2.choose), e u.2.choose, rfl⟩
  invFun v := ⟨Γ.typeOf (e.symm v.2.choose), e.symm v.2.choose, rfl⟩
  left_inv u := by
    apply Subtype.ext
    dsimp only
    set x := u.2.choose
    set w : Set.range Γ'.typeOf := ⟨Γ'.typeOf (e x), e x, rfl⟩
    have hw : Γ'.typeOf (e (e.symm w.2.choose)) = Γ'.typeOf (e x) := by
      simpa using w.2.choose_spec
    exact ((he (e.symm w.2.choose) x).mpr hw).trans u.2.choose_spec
  right_inv v := by
    apply Subtype.ext
    dsimp only
    set y' := v.2.choose
    set w : Set.range Γ.typeOf := ⟨Γ.typeOf (e.symm y'), e.symm y', rfl⟩
    have hw : Γ'.typeOf (e w.2.choose) = Γ'.typeOf (e (e.symm y')) :=
      (he w.2.choose (e.symm y')).mp w.2.choose_spec
    simpa using hw.trans (by simpa using v.2.choose_spec)

/-- Across a colorblind graph isomorphism between pregeometries over finite type sets of equal
cardinality, `IsIncidenceStructure` transfers in both directions. -/
theorem isIncidenceStructure_iff_of_colorblindIso_of_card_eq [Finite I] [Finite I']
    (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y))
    (hcard : Nat.card I = Nat.card I') :
    Γ.IsIncidenceStructure ↔ Γ'.IsIncidenceStructure := by
  have hncard : (Set.range Γ.typeOf).ncard = (Set.range Γ'.typeOf).ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact congrArg ENat.toNat (ENat.card_congr (Γ.rangeTypeEquiv Γ' e he))
  have hsurj : Function.Surjective Γ.typeOf ↔ Function.Surjective Γ'.typeOf := by
    rw [← Set.range_eq_univ, ← Set.range_eq_univ]
    refine ⟨fun h ↦ ?_, fun h' ↦ ?_⟩
    · refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
      rw [Set.ncard_univ, ← hcard, ← Set.ncard_univ, ← hncard, h]
    · refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
      rw [Set.ncard_univ, hcard, ← Set.ncard_univ, hncard, h']
  rw [Γ.isIncidenceStructure_iff, Γ'.isIncidenceStructure_iff]
  exact and_congr e.toEquiv.nonempty_congr hsurj

/-- Across a colorblind graph isomorphism between pregeometries over finite type sets of equal
cardinality, `IsIncidenceGeometry` transfers in both directions. -/
theorem isIncidenceGeometry_iff_of_colorblindIso_of_card_eq [Finite I] [Finite I']
    (e : Γ.graph ≃g Γ'.graph)
    (he : ∀ x y : X, Γ.typeOf x = Γ.typeOf y ↔ Γ'.typeOf (e x) = Γ'.typeOf (e y))
    (hcard : Nat.card I = Nat.card I') :
    Γ.IsIncidenceGeometry ↔ Γ'.IsIncidenceGeometry := by
  have hstr := Γ.isIncidenceStructure_iff_of_colorblindIso_of_card_eq Γ' e he hcard
  refine ⟨fun h ↦ ?_, fun h' ↦ ?_⟩
  · have ht := h.isIncidenceStructure.surjective_typeOf
    have ht' := (hstr.mp h.isIncidenceStructure).surjective_typeOf
    exact (Γ.isIncidenceGeometry_iff_of_iso Γ' e (Γ.isoTypeEquiv Γ' e he ht ht')
      fun x ↦ (Γ.isoTypeEquiv_typeOf Γ' e he ht ht' x).symm).mp h
  · have ht' := h'.isIncidenceStructure.surjective_typeOf
    have ht := (hstr.mpr h'.isIncidenceStructure).surjective_typeOf
    exact (Γ.isIncidenceGeometry_iff_of_iso Γ' e (Γ.isoTypeEquiv Γ' e he ht ht')
      fun x ↦ (Γ.isoTypeEquiv_typeOf Γ' e he ht ht' x).symm).mpr h'

end ColorblindTransport

/-! ### 3. Explicit computations on canonical models -/

section CanonicalModels

/-- `Pregeometry.point` has a subsingleton correlation group. -/
instance instSubsingletonPointCorrelation : Subsingleton point.Correlation :=
  ⟨fun f g ↦ Correlation.ext fun x ↦ Subsingleton.elim (f.1 x) (g.1 x)⟩

/-- Every correlation of `Pregeometry.point` is type-preserving. -/
theorem autSubgroup_point : point.autSubgroup = ⊤ := by
  ext f
  simp [mem_autSubgroup_iff]

/-- The correlation group of `Pregeometry.simplex I` is multiplicatively isomorphic to
`Equiv.Perm I`. -/
def simplexCorEquivPerm (I : Type*) : (simplex I).Correlation ≃* Equiv.Perm I where
  toFun f := f.1.toEquiv
  invFun σ :=
    ⟨{ toEquiv := σ
       map_rel_iff' := by
         intro x y
         simp [graph_adj_simplex, σ.injective.eq_iff] },
      by
        rw [mem_corSubgroup_iff]
        intro x y
        simp [σ.injective.eq_iff]⟩
  left_inv _ := Correlation.ext fun _ ↦ rfl
  right_inv _ := Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ rfl

@[simp]
theorem simplexCorEquivPerm_apply (I : Type*) (f : (simplex I).Correlation) (i : I) :
    simplexCorEquivPerm I f i = f.1 i := by
  rfl

@[simp]
theorem simplexCorEquivPerm_symm_apply (I : Type*) (σ : Equiv.Perm I) (i : I) :
    ((simplexCorEquivPerm I).symm σ).1 i = σ i := by
  rfl

/-- On `Pregeometry.simplex I`, the induced type permutation of a correlation coincides with its
underlying element permutation. -/
theorem typePerm_simplex (I : Type*) (ht : Function.Surjective (simplex I).typeOf)
    (f : (simplex I).Correlation) :
    (simplex I).typePerm ht f = simplexCorEquivPerm I f := by
  ext i
  have h := (simplex I).typePerm_typeOf ht f i
  simpa [typeOf_simplex] using h

/-- The type-preserving automorphism subgroup of `Pregeometry.simplex I` is trivial. -/
theorem autSubgroup_simplex (I : Type*) : (simplex I).autSubgroup = ⊥ := by
  ext f
  rw [mem_autSubgroup_iff, Subgroup.mem_bot, Correlation.ext_iff]
  simp

/-- Fiberwise permutations `α : I → Equiv.Perm A` act as type-preserving automorphisms of
`completeMultipartite I A`, yielding an isomorphism with its `autSubgroup`. -/
def completeMultipartiteFiberAutEquiv (I A : Type*) :
    (I → Equiv.Perm A) ≃* (completeMultipartite I A).autSubgroup where
  toFun α :=
    ⟨⟨{ toEquiv :=
          { toFun := fun p ↦ (p.1, α p.1 p.2)
            invFun := fun p ↦ (p.1, (α p.1).symm p.2)
            left_inv := fun p ↦ Prod.ext rfl ((α p.1).symm_apply_apply p.2)
            right_inv := fun p ↦ Prod.ext rfl ((α p.1).apply_symm_apply p.2) }
        map_rel_iff' := by
          intro x y
          simp [graph_adj_completeMultipartite] },
      by
        rw [mem_corSubgroup_iff]
        intro x y
        simp⟩,
      by
        rw [mem_autSubgroup_iff]
        intro x
        simp⟩
  invFun f i :=
    { toFun := fun a ↦ (f.1.1 (i, a)).2
      invFun := fun a ↦ (f⁻¹.1.1 (i, a)).2
      left_inv := fun a ↦ by
        dsimp only
        have hf : (f.1.1 (i, a)).1 = i := by
          simpa [typeOf_completeMultipartite] using
            (completeMultipartite I A).mem_autSubgroup_iff.mp f.2 (i, a)
        have hpair : (i, (f.1.1 (i, a)).2) = f.1.1 (i, a) := Prod.ext hf.symm rfl
        rw [hpair]
        exact congrArg Prod.snd (Correlation.inv_apply_self f.1 (i, a))
      right_inv := fun a ↦ by
        dsimp only
        have hfinv : (f⁻¹.1.1 (i, a)).1 = i := by
          simpa [typeOf_completeMultipartite] using
            (completeMultipartite I A).mem_autSubgroup_iff.mp f⁻¹.2 (i, a)
        have hpair : (i, (f⁻¹.1.1 (i, a)).2) = f⁻¹.1.1 (i, a) := Prod.ext hfinv.symm rfl
        rw [hpair]
        exact congrArg Prod.snd (Correlation.apply_inv_self f.1 (i, a)) }
  left_inv α := by
    ext i a
    rfl
  right_inv f := by
    apply Subtype.ext
    apply Correlation.ext
    rintro ⟨i, a⟩
    have hf : (f.1.1 (i, a)).1 = i := by
      simpa [typeOf_completeMultipartite] using
        (completeMultipartite I A).mem_autSubgroup_iff.mp f.2 (i, a)
    exact Prod.ext hf.symm rfl
  map_mul' _ _ := Subtype.ext <| Correlation.ext fun _ ↦ rfl

@[simp]
theorem completeMultipartiteFiberAutEquiv_apply (I A : Type*) (α : I → Equiv.Perm A)
    (p : I × A) :
    (completeMultipartiteFiberAutEquiv I A α).1.1 p = (p.1, α p.1 p.2) := by
  rfl

@[simp]
theorem completeMultipartiteFiberAutEquiv_symm_apply (I A : Type*)
    (f : (completeMultipartite I A).autSubgroup) (i : I) (a : A) :
    (completeMultipartiteFiberAutEquiv I A).symm f i a = (f.1.1 (i, a)).2 := by
  rfl

/-- Group homomorphism `(I → Equiv.Perm A) →* (completeMultipartite I A).autSubgroup` induced by
fiberwise permutations. -/
def completeMultipartiteFiberAutHom (I A : Type*) :
    (I → Equiv.Perm A) →* (completeMultipartite I A).autSubgroup :=
  (completeMultipartiteFiberAutEquiv I A).toMonoidHom

@[simp]
theorem completeMultipartiteFiberAutHom_apply (I A : Type*) (α : I → Equiv.Perm A)
    (p : I × A) :
    (completeMultipartiteFiberAutHom I A α).1.1 p = (p.1, α p.1 p.2) := by
  rfl

/-- The fiberwise automorphism homomorphism `completeMultipartiteFiberAutHom I A` is injective. -/
theorem completeMultipartiteFiberAutHom_injective (I A : Type*) :
    Function.Injective (completeMultipartiteFiberAutHom I A) :=
  (completeMultipartiteFiberAutEquiv I A).injective

/-- Type permutations `τ : Equiv.Perm I` act on the first coordinate of `completeMultipartite I A`
as correlations. -/
def completeMultipartiteTypeCorHom (I A : Type*) :
    Equiv.Perm I →* (completeMultipartite I A).Correlation where
  toFun τ :=
    ⟨{ toEquiv := Equiv.prodCongr τ (Equiv.refl A)
       map_rel_iff' := by
         intro x y
         simp [graph_adj_completeMultipartite, τ.injective.eq_iff] },
      by
        rw [mem_corSubgroup_iff]
        intro x y
        simp [τ.injective.eq_iff]⟩
  map_one' := Correlation.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := Correlation.ext fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem completeMultipartiteTypeCorHom_apply (I A : Type*) (τ : Equiv.Perm I) (p : I × A) :
    (completeMultipartiteTypeCorHom I A τ).1 p = (τ p.1, p.2) := by
  rfl

/-- When `A` is nonempty, `completeMultipartiteTypeCorHom I A` is a right inverse to `typePermHom`
and is therefore injective. -/
theorem typePerm_completeMultipartiteTypeCorHom (I A : Type*) [Nonempty A]
    (ht : Function.Surjective (completeMultipartite I A).typeOf) (τ : Equiv.Perm I) :
    (completeMultipartite I A).typePerm ht (completeMultipartiteTypeCorHom I A τ) = τ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  ext i
  have h := (completeMultipartite I A).typePerm_typeOf ht
    (completeMultipartiteTypeCorHom I A τ) (i, a₀)
  simpa [typeOf_completeMultipartite] using h

/-- When `A` is nonempty, the type-permutation embedding into
`(completeMultipartite I A).Correlation` is injective. -/
theorem completeMultipartiteTypeCorHom_injective (I A : Type*) [Nonempty A] :
    Function.Injective (completeMultipartiteTypeCorHom I A) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have ht : Function.Surjective (completeMultipartite I A).typeOf :=
    fun i ↦ ⟨(i, a₀), typeOf_completeMultipartite I A (i, a₀)⟩
  exact Function.LeftInverse.injective (typePerm_completeMultipartiteTypeCorHom I A ht)

/-- Reindexing action of `Equiv.Perm I` on `I → Equiv.Perm A` defined by
`(τ • α) i = α (τ⁻¹ i)`. -/
def completeMultipartiteSemidirectAct (I A : Type*) :
    Equiv.Perm I →* MulAut (I → Equiv.Perm A) where
  toFun τ :=
    { toFun := fun α i ↦ α (τ.symm i)
      invFun := fun α i ↦ α (τ i)
      left_inv := fun α ↦ funext fun i ↦ congrArg α (τ.symm_apply_apply i)
      right_inv := fun α ↦ funext fun i ↦ congrArg α (τ.apply_symm_apply i)
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

@[simp]
theorem completeMultipartiteSemidirectAct_apply (I A : Type*) (τ : Equiv.Perm I)
    (α : I → Equiv.Perm A) (i : I) :
    completeMultipartiteSemidirectAct I A τ α i = α (τ.symm i) := by
  rfl

/-- When `A` is nonempty, the correlation group of `completeMultipartite I A` is isomorphic to the
semidirect product `(I → Equiv.Perm A) ⋊ Equiv.Perm I`. -/
noncomputable def completeMultipartiteCorEquiv (I A : Type*) [Nonempty A] :
    ((I → Equiv.Perm A) ⋊[completeMultipartiteSemidirectAct I A] Equiv.Perm I) ≃*
      (completeMultipartite I A).Correlation where
  toFun s :=
    (completeMultipartiteFiberAutHom I A s.left).1 * completeMultipartiteTypeCorHom I A s.right
  invFun f :=
    let ht : Function.Surjective (completeMultipartite I A).typeOf :=
      fun i ↦ ⟨(i, Classical.arbitrary A), typeOf_completeMultipartite I A _⟩
    let τ := (completeMultipartite I A).typePerm ht f
    ⟨fun j ↦
      { toFun := fun a ↦ (f.1 (τ.symm j, a)).2
        invFun := fun b ↦ (f⁻¹.1 (j, b)).2
        left_inv := fun a ↦ by
          dsimp only
          have hfst : (f.1 (τ.symm j, a)).1 = j := by
            have h := (completeMultipartite I A).typePerm_typeOf ht f (τ.symm j, a)
            simpa [τ] using h.symm
          have hpair : (j, (f.1 (τ.symm j, a)).2) = f.1 (τ.symm j, a) := Prod.ext hfst.symm rfl
          rw [hpair]
          exact congrArg Prod.snd (Correlation.inv_apply_self f (τ.symm j, a))
        right_inv := fun b ↦ by
          dsimp only
          have hfst : (f⁻¹.1 (j, b)).1 = τ.symm j := by
            have h := (completeMultipartite I A).typePerm_typeOf ht f (f⁻¹.1 (j, b))
            have h' : τ (f⁻¹.1 (j, b)).1 = j := by
              simpa [τ, Correlation.apply_inv_self] using h
            exact τ.injective (by simpa using h')
          have hpair : (τ.symm j, (f⁻¹.1 (j, b)).2) = f⁻¹.1 (j, b) := Prod.ext hfst.symm rfl
          rw [hpair]
          exact congrArg Prod.snd (Correlation.apply_inv_self f (j, b)) },
      τ⟩
  left_inv s := by
    have ht : Function.Surjective (completeMultipartite I A).typeOf :=
      fun i ↦ ⟨(i, Classical.arbitrary A), typeOf_completeMultipartite I A _⟩
    have hτ :
        (completeMultipartite I A).typePerm ht
          ((completeMultipartiteFiberAutHom I A s.left).1 *
            completeMultipartiteTypeCorHom I A s.right) = s.right := by
      ext i
      obtain ⟨a₀⟩ := ‹Nonempty A›
      have h :=
        (completeMultipartite I A).typePerm_typeOf ht
          ((completeMultipartiteFiberAutHom I A s.left).1 *
            completeMultipartiteTypeCorHom I A s.right) (i, a₀)
      simpa using h
    ext i a
    · dsimp only
      simp [hτ]
    · exact congrFun (congrArg Equiv.toFun hτ) i
  right_inv f := by
    apply Correlation.ext
    rintro ⟨i, a⟩
    dsimp only [Correlation.mul_apply, completeMultipartiteFiberAutHom_apply,
      completeMultipartiteTypeCorHom_apply]
    set ht : Function.Surjective (completeMultipartite I A).typeOf :=
      fun j ↦ ⟨(j, Classical.arbitrary A), typeOf_completeMultipartite I A _⟩
    have hfst : (completeMultipartite I A).typePerm ht f i = (f.1 (i, a)).1 := by
      simpa [typeOf_completeMultipartite] using
        (completeMultipartite I A).typePerm_typeOf ht f (i, a)
    refine Prod.ext hfst ?_
    simp
  map_mul' s₁ s₂ := by
    apply Correlation.ext
    rintro ⟨i, a⟩
    simp

@[simp]
theorem completeMultipartiteCorEquiv_apply (I A : Type*) [Nonempty A]
    (s : (I → Equiv.Perm A) ⋊[completeMultipartiteSemidirectAct I A] Equiv.Perm I) (p : I × A) :
    (completeMultipartiteCorEquiv I A s).1 p = (s.right p.1, s.left (s.right p.1) p.2) := by
  rfl

/-- Evaluating the `Equiv.Perm I` component of `(completeMultipartiteCorEquiv I A).symm f` at `i`
gives the first coordinate of `f.1 (i, a)` for any `a : A`. -/
theorem completeMultipartiteCorEquiv_symm_right_apply (I A : Type*) [Nonempty A]
    (f : (completeMultipartite I A).Correlation) (i : I) (a : A) :
    ((completeMultipartiteCorEquiv I A).symm f).right i = (f.1 (i, a)).1 := by
  change (completeMultipartite I A).typePerm
    (fun j ↦ ⟨(j, Classical.arbitrary A), typeOf_completeMultipartite I A _⟩) f i = (f.1 (i, a)).1
  simpa [typeOf_completeMultipartite] using
    (completeMultipartite I A).typePerm_typeOf
      (fun j ↦ ⟨(j, Classical.arbitrary A), typeOf_completeMultipartite I A _⟩) f (i, a)

@[simp]
theorem completeMultipartiteCorEquiv_symm_left_symm_apply (I A : Type*) [Nonempty A]
    (f : (completeMultipartite I A).Correlation) (j : I) (b : A) :
    (((completeMultipartiteCorEquiv I A).symm f).left j).symm b = (f⁻¹.1 (j, b)).2 := by
  rfl

/-- Under `completeMultipartiteCorEquiv I A`, the normal factor `SemidirectProduct.inl.range`
maps onto `(completeMultipartite I A).autSubgroup`. -/
theorem map_inl_range_completeMultipartiteCorEquiv (I A : Type*) [Nonempty A] :
    SemidirectProduct.inl.range.map (completeMultipartiteCorEquiv I A).toMonoidHom =
      (completeMultipartite I A).autSubgroup := by
  ext f
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom,
    exists_exists_eq_and]
  constructor
  · rintro ⟨α, rfl⟩
    rw [mem_autSubgroup_iff]
    rintro ⟨i, a⟩
    simp
  · intro hf
    refine ⟨(completeMultipartiteFiberAutEquiv I A).symm ⟨f, hf⟩, ?_⟩
    apply Correlation.ext
    rintro ⟨i, a⟩
    have hfst : (f.1 (i, a)).1 = i := by
      simpa [typeOf_completeMultipartite] using
        (completeMultipartite I A).mem_autSubgroup_iff.mp hf (i, a)
    simp only [completeMultipartiteCorEquiv_apply, SemidirectProduct.right_inl,
      Equiv.Perm.coe_one, id_eq, SemidirectProduct.left_inl,
      completeMultipartiteFiberAutEquiv_symm_apply]
    exact Prod.ext hfst.symm rfl

/-- The type-preserving automorphism subgroup of `completeMultipartite (Fin 2) (Fin 2)` is
nontrivial. -/
theorem nontrivial_autSubgroup_completeMultipartite_fin_two :
    Nontrivial (completeMultipartite (Fin 2) (Fin 2)).autSubgroup := by
  refine ⟨completeMultipartiteFiberAutHom (Fin 2) (Fin 2) (fun _ ↦ Equiv.swap 0 1), 1, fun h ↦ ?_⟩
  have h00 := congrArg (fun g : (completeMultipartite (Fin 2) (Fin 2)).autSubgroup ↦
    g.1.1 (0, 0)) h
  simp at h00

/-- On `Pregeometry.threePath`, the type-permutation homomorphism `typePermHom` is not surjective:
no correlation maps the unique degree-2 middle element `1` to `0`. -/
theorem not_surjective_typePermHom_threePath :
    ¬ Function.Surjective
        (threePath.typePermHom isIncidenceStructure_threePath.surjective_typeOf) := by
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj (Equiv.swap 0 1)
  have hf1 : f.1 1 = 0 := by
    have h := threePath.typePerm_typeOf isIncidenceStructure_threePath.surjective_typeOf f 1
    rw [typePermHom_apply] at hf
    rw [hf, typeOf_threePath, typeOf_threePath] at h
    exact h.symm
  have hdeg : threePath.elemDegree (f.1 1) = threePath.elemDegree 1 :=
    threePath.elemDegree_correlation f 1
  rw [hf1] at hdeg
  have hdeg0 : threePath.elemDegree 0 = 1 := by
    have hset : {y : Fin 3 | threePath.Inc y 0} = {1} := by
      ext y
      rw [Set.mem_ofPred_eq, inc_iff_adj, graph_adj_threePath, Set.mem_singleton_iff]
      fin_cases y <;> decide
    rw [threePath.elemDegree_def, hset, Nat.card_unique]
  have hdeg1 : threePath.elemDegree 1 = 2 := by
    have hset : {y : Fin 3 | threePath.Inc y 1} = ({0, 2} : Set (Fin 3)) := by
      ext y
      rw [Set.mem_ofPred_eq, inc_iff_adj, graph_adj_threePath, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      fin_cases y <;> decide
    rw [threePath.elemDegree_def, hset]
    simp
  omega

end CanonicalModels

end Pregeometry

end PaperLib.Buekenhout
