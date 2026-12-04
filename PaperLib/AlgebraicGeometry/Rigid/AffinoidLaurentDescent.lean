module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Comap
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Separated
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basic

import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Basic
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basis
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Classical Laurent Subdomains and Sheaf Gluing on the Weak Affinoid Site

Let $K$ be a complete nontrivially normed ultrametric field and $A$ a commutative $K$-algebra
satisfying `Fact (IsAffinoidAlgebra K A)` without any chosen norm or reducedness assumption. This
module bridges the native Laurent and rational fraction algebras of `TauCeti` with the bundled
poset `TauCeti.AffinoidSubdomain K A`, its contravariant pullback maps, its weak $G$-topology
`TauCeti.AffinoidSubdomain.weakGTopology`, and its coordinate-algebra presheaf
`TauCeti.AffinoidSubdomain.presheaf`:

- **Classical Laurent and rational subdomains**: lower (`laurentLe f`), upper (`laurentGe f`),
  and overlap (`laurentEq f`) Laurent subdomains of $\mathrm{Sp}(A)$ represented via
  `TauCeti.LaurentFraction`, relative Laurent subdomains (`relLaurentLe`, `relLaurentGe`,
  `relLaurentEq`) on $V \subseteq \mathrm{Sp}(A)$ for $f \in \mathcal{O}(V)$, and rational
  subdomains (`rational g f h`) for unit-ideal generators.
- **Lattice identities, pullback functoriality, and admissible covers**: binary meet and union
  identities, specializations at `⊤`, contravariant pullback under `comap φ`, and weak-$G$-site
  admissibility of two-piece Laurent covers and standard rational covers.
- **Full sheaf gluing and Tate-algebra non-degeneracy**: unique algebraic and categorical sheaf
  gluing (`CategoryTheory.Presieve.IsSheafFor`) on global and relative two-piece Laurent covers
  (retaining all nilpotents), together with strict properness and overlap non-emptiness witnesses on
  $K\langle X_0 \rangle$.

## Main declarations

- `PaperLib.AffinoidSubdomain.laurentLe`, `PaperLib.AffinoidSubdomain.laurentGe`,
  `PaperLib.AffinoidSubdomain.laurentEq`: classical lower, upper, and overlap Laurent subdomains of
  $\mathrm{Sp}(A)$.
- `PaperLib.AffinoidSubdomain.relLaurentLe`, `PaperLib.AffinoidSubdomain.relLaurentGe`,
  `PaperLib.AffinoidSubdomain.relLaurentEq`: relative Laurent subdomains of an arbitrary affinoid
  subdomain $V \subseteq \mathrm{Sp}(A)$ cut out by $f \in \mathcal{O}(V)$.
- `PaperLib.AffinoidSubdomain.rational`: rational subdomain $R(f/g) \subseteq \mathrm{Sp}(A)$ for
  unit-ideal generators.
- `PaperLib.AffinoidSubdomain.laurentLe_inf_laurentGe`,
  `PaperLib.AffinoidSubdomain.relLaurentLe_inf_relLaurentGe`,
  `PaperLib.AffinoidSubdomain.comap_laurentLe`, `PaperLib.AffinoidSubdomain.comap_laurentGe`,
  `PaperLib.AffinoidSubdomain.comap_laurentEq`, `PaperLib.AffinoidSubdomain.comap_rational`:
  semilattice meet and contravariant pullback identities.
- `PaperLib.AffinoidSubdomain.weakGTopology_covers_laurentPair`,
  `PaperLib.AffinoidSubdomain.weakGTopology_covers_relLaurentPair`,
  `PaperLib.AffinoidSubdomain.weakGTopology_covers_rationalSelf`: weak $G$-topology admissible
  cover theorems.
- `PaperLib.AffinoidSubdomain.existsUnique_toSections_laurentPair`,
  `PaperLib.AffinoidSubdomain.existsUnique_restrict_relLaurentPair`,
  `PaperLib.AffinoidSubdomain.isSheafFor_relLaurentPair`,
  `PaperLib.AffinoidSubdomain.isSheafFor_laurentPair`: unique algebraic and categorical sheaf
  gluing on two-piece Laurent covers.
- `PaperLib.AffinoidSubdomain.instFactIsAffinoidAlgebraTate`: canonical
  `Fact (IsAffinoidAlgebra K _)` witness for finite-variable Tate algebras.
- `PaperLib.AffinoidSubdomain.bot_lt_laurentLe_tate_scaledX`,
  `PaperLib.AffinoidSubdomain.laurentLe_tate_scaledX_lt_top`,
  `PaperLib.AffinoidSubdomain.bot_lt_laurentGe_tate_scaledX`,
  `PaperLib.AffinoidSubdomain.laurentGe_tate_scaledX_lt_top`,
  `PaperLib.AffinoidSubdomain.laurentEq_tate_scaledX_ne_bot`: strict properness and overlap
  non-emptiness witnesses on $K\langle X_0 \rangle$.
-/

public section

open CategoryTheory Opposite _root_.MvPowerSeries

namespace PaperLib.AffinoidSubdomain

open TauCeti TauCeti.AffinoidSubdomain

universe u

section Subdomains

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]

private theorem exists_representation_of_laurentDomain {r s : ℕ} (f : Fin r → A) (g : Fin s → A)
    {U : Set (MaximalSpectrum A)} (hU : U = laurentDomain K f g) :
    ∃ B : CommAlgCat.{u} K, ∃ φ : A →ₐ[K] B, IsAffinoidSubdomainMap φ U := by
  let _ := hA.out.residueNormedCommRing
  let _ := hA.out.residueNormedAlgebra
  have := hA.out.isUltrametricDist_residueNormedCommRing
  have := hA.out.completeSpace_residueNormedCommRing
  exact ⟨CommAlgCat.of K (LaurentFraction f g), IsScalarTower.toAlgHom K A _,
    hU ▸ LaurentFraction.isAffinoidSubdomainMap hA.out⟩

/-- The lower classical Laurent (Weierstrass) affinoid subdomain
$\{x \in \mathrm{Sp}(A) \mid |f(x)| \le 1\}$ associated to $f \in A$, represented by the Laurent
fraction algebra $A\langle f \rangle$. -/
noncomputable def laurentLe (f : A) : AffinoidSubdomain K A where
  carrier := {x : MaximalSpectrum A | pointNorm K x f ≤ 1}
  exists_representation := exists_representation_of_laurentDomain
    (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → A) (by ext x; simp [mem_laurentDomain])

/-- The underlying carrier of `laurentLe f` is $\{x \in \mathrm{Sp}(A) \mid |f(x)| \le 1\}$. -/
theorem laurentLe_def (f : A) :
    (laurentLe f : AffinoidSubdomain K A).carrier = {x | pointNorm K x f ≤ 1} := (rfl)

/-- Set coercion of `laurentLe f` to $\{x \in \mathrm{Sp}(A) \mid |f(x)| \le 1\}$. -/
@[simp]
theorem coe_laurentLe (f : A) :
    ((laurentLe f : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) =
      {x | pointNorm K x f ≤ 1} := (rfl)

/-- Membership criterion for `laurentLe f`. -/
@[simp, grind =]
theorem mem_laurentLe {f : A} {x : MaximalSpectrum A} :
    x ∈ (laurentLe f : AffinoidSubdomain K A) ↔ pointNorm K x f ≤ 1 := Iff.rfl

/-- The upper classical Laurent affinoid subdomain $\{x \in \mathrm{Sp}(A) \mid 1 \le |f(x)|\}$
associated to $f \in A$, represented by the Laurent fraction algebra $A\langle f^{-1} \rangle$. -/
noncomputable def laurentGe (f : A) : AffinoidSubdomain K A where
  carrier := {x : MaximalSpectrum A | 1 ≤ pointNorm K x f}
  exists_representation := exists_representation_of_laurentDomain
    (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ f) (by ext x; simp [mem_laurentDomain])

/-- The underlying carrier of `laurentGe f` is $\{x \in \mathrm{Sp}(A) \mid 1 \le |f(x)|\}$. -/
theorem laurentGe_def (f : A) :
    (laurentGe f : AffinoidSubdomain K A).carrier = {x | 1 ≤ pointNorm K x f} := (rfl)

/-- Set coercion of `laurentGe f` to $\{x \in \mathrm{Sp}(A) \mid 1 \le |f(x)|\}$. -/
@[simp]
theorem coe_laurentGe (f : A) :
    ((laurentGe f : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) =
      {x | 1 ≤ pointNorm K x f} := (rfl)

/-- Membership criterion for `laurentGe f`. -/
@[simp, grind =]
theorem mem_laurentGe {f : A} {x : MaximalSpectrum A} :
    x ∈ (laurentGe f : AffinoidSubdomain K A) ↔ 1 ≤ pointNorm K x f := Iff.rfl

/-- The overlap classical Laurent affinoid subdomain $\{x \in \mathrm{Sp}(A) \mid |f(x)| = 1\}$
associated to $f \in A$, represented by the Laurent fraction algebra
$A\langle f, f^{-1} \rangle$. -/
noncomputable def laurentEq (f : A) : AffinoidSubdomain K A where
  carrier := {x : MaximalSpectrum A | pointNorm K x f = 1}
  exists_representation := exists_representation_of_laurentDomain
    (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f) (by ext x; simp [mem_laurentDomain, le_antisymm_iff])

/-- The underlying carrier of `laurentEq f` is $\{x \in \mathrm{Sp}(A) \mid |f(x)| = 1\}$. -/
theorem laurentEq_def (f : A) :
    (laurentEq f : AffinoidSubdomain K A).carrier = {x | pointNorm K x f = 1} := (rfl)

/-- Set coercion of `laurentEq f` to $\{x \in \mathrm{Sp}(A) \mid |f(x)| = 1\}$. -/
@[simp]
theorem coe_laurentEq (f : A) :
    ((laurentEq f : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) =
      {x | pointNorm K x f = 1} := (rfl)

/-- Membership criterion for `laurentEq f`. -/
@[simp, grind =]
theorem mem_laurentEq {f : A} {x : MaximalSpectrum A} :
    x ∈ (laurentEq f : AffinoidSubdomain K A) ↔ pointNorm K x f = 1 := Iff.rfl

/-- The relative lower Laurent affinoid subdomain inside $V \subseteq \mathrm{Sp}(A)$ cut out by a
section $f \in \mathcal{O}(V)$, defined as the image in $\mathrm{Sp}(A)$ of `laurentLe f` on
$\mathrm{Sp}(\mathcal{O}(V))$ and represented by transitivity of affinoid subdomain maps. -/
noncomputable def relLaurentLe (V : AffinoidSubdomain K A) (f : V.sections) :
    AffinoidSubdomain K A where
  carrier := V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
    {y : MaximalSpectrum V.sections | pointNorm K y f ≤ 1}
  exists_representation := by
    let _ : Fact (IsAffinoidAlgebra K V.sections) := ⟨V.isAffinoidAlgebra⟩
    exact ⟨_, _, V.isAffinoidSubdomainMap.comp hA.out
      (laurentLe f : AffinoidSubdomain K V.sections).isAffinoidSubdomainMap⟩

/-- The relative upper Laurent affinoid subdomain inside $V \subseteq \mathrm{Sp}(A)$ cut out by a
section $f \in \mathcal{O}(V)$, defined as the image in $\mathrm{Sp}(A)$ of `laurentGe f` on
$\mathrm{Sp}(\mathcal{O}(V))$ and represented by transitivity of affinoid subdomain maps. -/
noncomputable def relLaurentGe (V : AffinoidSubdomain K A) (f : V.sections) :
    AffinoidSubdomain K A where
  carrier := V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
    {y : MaximalSpectrum V.sections | 1 ≤ pointNorm K y f}
  exists_representation := by
    let _ : Fact (IsAffinoidAlgebra K V.sections) := ⟨V.isAffinoidAlgebra⟩
    exact ⟨_, _, V.isAffinoidSubdomainMap.comp hA.out
      (laurentGe f : AffinoidSubdomain K V.sections).isAffinoidSubdomainMap⟩

/-- The relative overlap Laurent affinoid subdomain inside $V \subseteq \mathrm{Sp}(A)$ cut out by
a section $f \in \mathcal{O}(V)$, defined as the image in $\mathrm{Sp}(A)$ of `laurentEq f` on
$\mathrm{Sp}(\mathcal{O}(V))$ and represented by transitivity of affinoid subdomain maps. -/
noncomputable def relLaurentEq (V : AffinoidSubdomain K A) (f : V.sections) :
    AffinoidSubdomain K A where
  carrier := V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
    {y : MaximalSpectrum V.sections | pointNorm K y f = 1}
  exists_representation := by
    let _ : Fact (IsAffinoidAlgebra K V.sections) := ⟨V.isAffinoidAlgebra⟩
    exact ⟨_, _, V.isAffinoidSubdomainMap.comp hA.out
      (laurentEq f : AffinoidSubdomain K V.sections).isAffinoidSubdomainMap⟩

/-- Explicit carrier formula for `relLaurentLe V f`. -/
theorem relLaurentLe_def (V : AffinoidSubdomain K A) (f : V.sections) :
    (relLaurentLe V f).carrier =
      V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
        {y : MaximalSpectrum V.sections | pointNorm K y f ≤ 1} := (rfl)

/-- Set coercion formula for `relLaurentLe V f`. -/
@[simp]
theorem coe_relLaurentLe (V : AffinoidSubdomain K A) (f : V.sections) :
    (relLaurentLe V f : Set (MaximalSpectrum A)) =
      V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
        {y : MaximalSpectrum V.sections | pointNorm K y f ≤ 1} := (rfl)

/-- Pointwise membership criterion for `relLaurentLe V f`. -/
@[grind =]
theorem mem_relLaurentLe_iff {V : AffinoidSubdomain K A} {f : V.sections}
    {x : MaximalSpectrum A} :
    x ∈ relLaurentLe V f ↔
      ∃ y : MaximalSpectrum V.sections,
        pointNorm K y f ≤ 1 ∧ V.isAffinoidAlgebra.maximalSpectrumComap V.toSections y = x :=
  Iff.rfl

/-- `relLaurentLe V f` is contained in $V$. -/
theorem relLaurentLe_le (V : AffinoidSubdomain K A) (f : V.sections) :
    relLaurentLe V f ≤ V := by
  rw [← SetLike.coe_subset_coe, coe_relLaurentLe]
  exact (Set.image_subset_range _ _).trans
    V.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset

/-- Explicit carrier formula for `relLaurentGe V f`. -/
theorem relLaurentGe_def (V : AffinoidSubdomain K A) (f : V.sections) :
    (relLaurentGe V f).carrier =
      V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
        {y : MaximalSpectrum V.sections | 1 ≤ pointNorm K y f} := (rfl)

/-- Set coercion formula for `relLaurentGe V f`. -/
@[simp]
theorem coe_relLaurentGe (V : AffinoidSubdomain K A) (f : V.sections) :
    (relLaurentGe V f : Set (MaximalSpectrum A)) =
      V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
        {y : MaximalSpectrum V.sections | 1 ≤ pointNorm K y f} := (rfl)

/-- Pointwise membership criterion for `relLaurentGe V f`. -/
@[grind =]
theorem mem_relLaurentGe_iff {V : AffinoidSubdomain K A} {f : V.sections}
    {x : MaximalSpectrum A} :
    x ∈ relLaurentGe V f ↔
      ∃ y : MaximalSpectrum V.sections,
        1 ≤ pointNorm K y f ∧ V.isAffinoidAlgebra.maximalSpectrumComap V.toSections y = x :=
  Iff.rfl

/-- `relLaurentGe V f` is contained in $V$. -/
theorem relLaurentGe_le (V : AffinoidSubdomain K A) (f : V.sections) :
    relLaurentGe V f ≤ V := by
  rw [← SetLike.coe_subset_coe, coe_relLaurentGe]
  exact (Set.image_subset_range _ _).trans
    V.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset

/-- Explicit carrier formula for `relLaurentEq V f`. -/
theorem relLaurentEq_def (V : AffinoidSubdomain K A) (f : V.sections) :
    (relLaurentEq V f).carrier =
      V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
        {y : MaximalSpectrum V.sections | pointNorm K y f = 1} := (rfl)

/-- Set coercion formula for `relLaurentEq V f`. -/
@[simp]
theorem coe_relLaurentEq (V : AffinoidSubdomain K A) (f : V.sections) :
    (relLaurentEq V f : Set (MaximalSpectrum A)) =
      V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
        {y : MaximalSpectrum V.sections | pointNorm K y f = 1} := (rfl)

/-- Pointwise membership criterion for `relLaurentEq V f`. -/
@[grind =]
theorem mem_relLaurentEq_iff {V : AffinoidSubdomain K A} {f : V.sections}
    {x : MaximalSpectrum A} :
    x ∈ relLaurentEq V f ↔
      ∃ y : MaximalSpectrum V.sections,
        pointNorm K y f = 1 ∧ V.isAffinoidAlgebra.maximalSpectrumComap V.toSections y = x :=
  Iff.rfl

/-- `relLaurentEq V f` is contained in $V$. -/
theorem relLaurentEq_le (V : AffinoidSubdomain K A) (f : V.sections) :
    relLaurentEq V f ≤ V := by
  rw [← SetLike.coe_subset_coe, coe_relLaurentEq]
  exact (Set.image_subset_range _ _).trans
    V.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset

/-- The classical rational affinoid subdomain
$R(f/g) = \{x \in \mathrm{Sp}(A) \mid |g(x)| \ne 0 \text{ and } \forall i, |f_i(x)| \le |g(x)|\}$
associated to $g \in A$ and $f : \mathrm{Fin}\, m \to A$ generating the unit ideal of $A$,
represented by the rational fraction algebra $A\langle f/g \rangle$. -/
noncomputable def rational {m : ℕ} (g : A) (f : Fin m → A)
    (h : Ideal.span (insert g (Set.range f)) = ⊤) : AffinoidSubdomain K A where
  carrier := rationalDomain K g f
  exists_representation := by
    let _ := hA.out.residueNormedCommRing
    let _ := hA.out.residueNormedAlgebra
    have := hA.out.isUltrametricDist_residueNormedCommRing
    have := hA.out.completeSpace_residueNormedCommRing
    exact ⟨CommAlgCat.of K (RationalFraction g f), IsScalarTower.toAlgHom K A _,
      RationalFraction.isAffinoidSubdomainMap hA.out h⟩

/-- The underlying carrier of `rational g f h` is `TauCeti.rationalDomain K g f`. -/
theorem rational_def {m : ℕ} (g : A) (f : Fin m → A)
    (h : Ideal.span (insert g (Set.range f)) = ⊤) :
    (rational g f h : AffinoidSubdomain K A).carrier = rationalDomain K g f := (rfl)

/-- Set coercion of `rational g f h` to `TauCeti.rationalDomain K g f`. -/
@[simp]
theorem coe_rational {m : ℕ} (g : A) (f : Fin m → A)
    (h : Ideal.span (insert g (Set.range f)) = ⊤) :
    ((rational g f h : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) =
      rationalDomain K g f := (rfl)

/-- Membership criterion for the rational subdomain `rational g f h`. -/
@[simp, grind =]
theorem mem_rational {m : ℕ} {g : A} {f : Fin m → A}
    {h : Ideal.span (insert g (Set.range f)) = ⊤} {x : MaximalSpectrum A} :
    x ∈ (rational g f h : AffinoidSubdomain K A) ↔
      pointNorm K x g ≠ 0 ∧ ∀ i, pointNorm K x (f i) ≤ pointNorm K x g := by
  rw [← SetLike.mem_coe, coe_rational, mem_rationalDomain]

/-! ### Lattice identities, contravariant pullback, and weak-site covers -/

/-- The intersection of the lower and upper Laurent subdomains of $f$ is the overlap annulus
`laurentEq f`. -/
@[simp, grind =]
theorem laurentLe_inf_laurentGe (f : A) :
    (laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f = laurentEq f := by
  ext x
  simp [le_antisymm_iff]

/-- The lower and upper Laurent subdomains of $f$ cover the classical spectrum $\mathrm{Sp}(A)$. -/
theorem coe_laurentLe_union_laurentGe (f : A) :
    ((laurentLe f : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) ∪
      (laurentGe f : AffinoidSubdomain K A) = Set.univ := by
  ext x
  simpa using le_total (pointNorm K x f) 1

/-- For any affinoid subdomain $V \subseteq \mathrm{Sp}(A)$ and $f \in \mathcal{O}(V)$, the meet of
`relLaurentLe V f` and `relLaurentGe V f` is `relLaurentEq V f`. -/
@[simp, grind =]
theorem relLaurentLe_inf_relLaurentGe (V : AffinoidSubdomain K A) (f : V.sections) :
    relLaurentLe V f ⊓ relLaurentGe V f = relLaurentEq V f := by
  apply SetLike.coe_injective
  rw [coe_inf, coe_relLaurentLe, coe_relLaurentGe, coe_relLaurentEq,
    ← Set.image_inter (V.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out)]
  congr 1
  ext y
  simp [le_antisymm_iff]

/-- For any affinoid subdomain $V \subseteq \mathrm{Sp}(A)$ and $f \in \mathcal{O}(V)$, the
relative Laurent pieces `relLaurentLe V f` and `relLaurentGe V f` cover $V$. -/
theorem coe_relLaurentLe_union_relLaurentGe (V : AffinoidSubdomain K A) (f : V.sections) :
    (relLaurentLe V f : Set (MaximalSpectrum A)) ∪ relLaurentGe V f = V := by
  rw [coe_relLaurentLe, coe_relLaurentGe, ← Set.image_union]
  have huniv : {y : MaximalSpectrum V.sections | pointNorm K y f ≤ 1} ∪
      {y : MaximalSpectrum V.sections | 1 ≤ pointNorm K y f} = Set.univ := by
    ext y
    simpa using le_total (pointNorm K y f) 1
  rw [huniv, Set.image_univ, V.isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out]

private theorem exists_maximalSpectrumComap_top_eq (x : MaximalSpectrum A) :
    ∃ y : MaximalSpectrum (⊤ : AffinoidSubdomain K A).sections,
      (⊤ : AffinoidSubdomain K A).isAffinoidAlgebra.maximalSpectrumComap
        (⊤ : AffinoidSubdomain K A).toSections y = x := by
  change x ∈ Set.range ((⊤ : AffinoidSubdomain K A).isAffinoidAlgebra.maximalSpectrumComap
    (⊤ : AffinoidSubdomain K A).toSections)
  rw [(⊤ : AffinoidSubdomain K A).isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out,
    coe_top]
  exact Set.mem_univ x

/-- Specializing `relLaurentLe` to `⊤` and the image of $f \in A$ recovers `laurentLe f`. -/
@[simp, grind =]
theorem top_relLaurentLe_toSections (f : A) :
    relLaurentLe (⊤ : AffinoidSubdomain K A) ((⊤ : AffinoidSubdomain K A).toSections f) =
      laurentLe f := by
  ext x
  rw [mem_relLaurentLe_iff, mem_laurentLe]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦
      hyx ▸ (IsAffinoidAlgebra.pointNorm_maximalSpectrumComap _ _ y f).trans_le hy,
    fun hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_maximalSpectrumComap_top_eq (K := K) x
  exact ⟨y, (IsAffinoidAlgebra.pointNorm_maximalSpectrumComap _ _ y f).symm.trans_le hx, rfl⟩

/-- Specializing `relLaurentGe` to `⊤` and the image of $f \in A$ recovers `laurentGe f`. -/
@[simp, grind =]
theorem top_relLaurentGe_toSections (f : A) :
    relLaurentGe (⊤ : AffinoidSubdomain K A) ((⊤ : AffinoidSubdomain K A).toSections f) =
      laurentGe f := by
  ext x
  rw [mem_relLaurentGe_iff, mem_laurentGe]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦
      hyx ▸ hy.trans_eq (IsAffinoidAlgebra.pointNorm_maximalSpectrumComap _ _ y f).symm,
    fun hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_maximalSpectrumComap_top_eq (K := K) x
  exact ⟨y, hx.trans_eq (IsAffinoidAlgebra.pointNorm_maximalSpectrumComap _ _ y f), rfl⟩

/-- Specializing `relLaurentEq` to `⊤` and the image of $f \in A$ recovers `laurentEq f`. -/
@[simp, grind =]
theorem top_relLaurentEq_toSections (f : A) :
    relLaurentEq (⊤ : AffinoidSubdomain K A) ((⊤ : AffinoidSubdomain K A).toSections f) =
      laurentEq f := by
  rw [← relLaurentLe_inf_relLaurentGe, top_relLaurentLe_toSections, top_relLaurentGe_toSections,
    laurentLe_inf_laurentGe]

/-- Pulling back `laurentLe f` along a morphism of affinoid algebras $\varphi : A \to B$ gives
`laurentLe (φ f)`. -/
@[simp, grind =]
theorem comap_laurentLe (f : A) {B : Type u} [CommRing B] [Algebra K B]
    [Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    (laurentLe f : AffinoidSubdomain K A).comap φ = laurentLe (φ f) := by
  ext x
  simp

/-- Pulling back `laurentGe f` along a morphism of affinoid algebras $\varphi : A \to B$ gives
`laurentGe (φ f)`. -/
@[simp, grind =]
theorem comap_laurentGe (f : A) {B : Type u} [CommRing B] [Algebra K B]
    [Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    (laurentGe f : AffinoidSubdomain K A).comap φ = laurentGe (φ f) := by
  ext x
  simp

/-- Pulling back `laurentEq f` along a morphism of affinoid algebras $\varphi : A \to B$ gives
`laurentEq (φ f)`. -/
@[simp, grind =]
theorem comap_laurentEq (f : A) {B : Type u} [CommRing B] [Algebra K B]
    [Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    (laurentEq f : AffinoidSubdomain K A).comap φ = laurentEq (φ f) := by
  ext x
  simp

/-- Pulling back a rational subdomain $R(f/g)$ along $\varphi : A \to B$ gives the rational
subdomain $R(\varphi \circ f / \varphi(g))$. -/
@[simp]
theorem comap_rational {m : ℕ} (g : A) (f : Fin m → A)
    (h : Ideal.span (insert g (Set.range f)) = ⊤) {B : Type u} [CommRing B] [Algebra K B]
    [hB : Fact (IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    (rational g f h : AffinoidSubdomain K A).comap φ =
      rational (φ g) (φ ∘ f) (by
        rw [Set.range_comp, ← Set.image_insert_eq, ← Ideal.map_span, h, Ideal.map_top]) := by
  apply SetLike.coe_injective
  rw [coe_comap, coe_rational, coe_rational, hB.out.preimage_maximalSpectrumComap_rationalDomain]

/-- The two-piece Laurent family `{laurentLe f, laurentGe f}` is an admissible cover of `⊤` in the
weak affinoid $G$-topology. -/
theorem weakGTopology_covers_laurentPair (f : A) :
    (weakGTopology (K := K) (A := A)).Covers ⊤ {laurentLe f, laurentGe f} := by
  rw [weakGTopology_covers_iff_of_finite (Set.toFinite _)]
  rw [Set.image_pair, Set.sUnion_pair, coe_top]
  exact coe_laurentLe_union_laurentGe f

/-- For any affinoid subdomain $V \subseteq \mathrm{Sp}(A)$ and $f \in \mathcal{O}(V)$, the
two-piece relative Laurent family `{relLaurentLe V f, relLaurentGe V f}` is an admissible cover of
$V$ in the weak affinoid $G$-topology. -/
theorem weakGTopology_covers_relLaurentPair (V : AffinoidSubdomain K A) (f : V.sections) :
    (weakGTopology (K := K) (A := A)).Covers V {relLaurentLe V f, relLaurentGe V f} := by
  rw [weakGTopology_covers_iff_of_finite (Set.toFinite _)]
  rw [Set.image_pair, Set.sUnion_pair]
  exact coe_relLaurentLe_union_relLaurentGe V f

/-- For any finite tuple $g : \mathrm{Fin}\, n \to A$ generating the unit ideal of $A$, the
standard rational subdomains $R(g/g_i)$ form an admissible cover of `⊤` in the weak affinoid
$G$-topology. -/
theorem weakGTopology_covers_rationalSelf {n : ℕ} (g : Fin n → A)
    (hg : Ideal.span (Set.range g) = ⊤) :
    (weakGTopology (K := K) (A := A)).Covers ⊤
      (Set.range fun i : Fin n ↦
        rational (g i) g (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)])) := by
  rw [weakGTopology_covers_iff_of_finite (Set.finite_range _)]
  rw [Set.sUnion_image, Set.biUnion_range]
  simpa only [coe_rational, coe_top] using (hA.out.iUnion_rationalDomain_self_eq_univ_iff g).mpr hg

/-! ### Full sheaf gluing on two-piece classical Laurent covers -/

/-- **Algebraic sheaf gluing on the classical two-piece Laurent cover.** Let $A$ be an affinoid
$K$-algebra (with no chosen norm and retaining all nilpotents) and $f \in A$. Any sections
$s_1 \in \mathcal{O}(U_{\le}(f))$ on `laurentLe f` and $s_2 \in \mathcal{O}(U_{\ge}(f))$ on
`laurentGe f` with equal restrictions to `laurentLe f ⊓ laurentGe f` come from a unique element
$a \in A$. -/
theorem existsUnique_toSections_laurentPair (f : A)
    (s₁ : (laurentLe f : AffinoidSubdomain K A).sections)
    (s₂ : (laurentGe f : AffinoidSubdomain K A).sections)
    (h : restrict (inf_le_left : (laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f ≤ _) s₁ =
      restrict (inf_le_right : (laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f ≤ _) s₂) :
    ∃! a : A, (laurentLe f : AffinoidSubdomain K A).toSections a = s₁ ∧
      (laurentGe f : AffinoidSubdomain K A).toSections a = s₂ := by
  let _ := hA.out.residueNormedCommRing
  let _ := hA.out.residueNormedAlgebra
  have := hA.out.isUltrametricDist_residueNormedCommRing
  have := hA.out.completeSpace_residueNormedCommRing
  have hLe : IsAffinoidSubdomainMap
      (IsScalarTower.toAlgHom K A (LaurentFraction (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → A)))
      ((laurentLe f : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) := by
    convert LaurentFraction.isAffinoidSubdomainMap hA.out using 1; ext x; simp [mem_laurentDomain]
  have hGe : IsAffinoidSubdomainMap
      (IsScalarTower.toAlgHom K A (LaurentFraction (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ f)))
      ((laurentGe f : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) := by
    convert LaurentFraction.isAffinoidSubdomainMap hA.out using 1; ext x; simp [mem_laurentDomain]
  have hOv : IsAffinoidSubdomainMap
      (IsScalarTower.toAlgHom K A (LaurentFraction (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)))
      (↑((laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f) : Set (MaximalSpectrum A)) := by
    convert LaurentFraction.isAffinoidSubdomainMap hA.out using 1
    ext x
    simp [mem_laurentDomain, le_antisymm_iff]
  let eLe := (laurentLe f : AffinoidSubdomain K A).sectionsAlgEquiv hLe
  let eGe := (laurentGe f : AffinoidSubdomain K A).sectionsAlgEquiv hGe
  let eOv := ((laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f).sectionsAlgEquiv hOv
  have sqLe := sectionsAlgEquiv_restrict
    (U := (laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f) (V := laurentLe f)
    inf_le_left hLe hOv ((LaurentCover.leToOverlap f).restrictScalars K)
    (AlgHom.ext fun a ↦ (LaurentCover.leToOverlap f).commutes a)
  have sqGe := sectionsAlgEquiv_restrict
    (U := (laurentLe f : AffinoidSubdomain K A) ⊓ laurentGe f) (V := laurentGe f)
    inf_le_right hGe hOv ((LaurentCover.geToOverlap f).restrictScalars K)
    (AlgHom.ext fun a ↦ (LaurentCover.geToOverlap f).commutes a)
  have hcompat : LaurentCover.leToOverlap f (eLe s₁) = LaurentCover.geToOverlap f (eGe s₂) := by
    have h₁ := DFunLike.congr_fun sqLe s₁
    have h₂ := DFunLike.congr_fun sqGe s₂
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars'] at h₁ h₂
    exact (h₁.symm.trans (congrArg eOv h)).trans h₂
  obtain ⟨a, ⟨ha₁, ha₂⟩, huniq⟩ :=
    LaurentCover.existsUnique_gluing hA.out f (eLe s₁) (eGe s₂) hcompat
  refine ⟨a, ⟨eLe.injective ?_, eGe.injective ?_⟩, fun b ⟨hb₁, hb₂⟩ ↦ huniq b ⟨?_, ?_⟩⟩
  · simpa [eLe] using ha₁
  · simpa [eGe] using ha₂
  · simp [eLe, ← hb₁]
  · simp [eGe, ← hb₂]

/-- **Algebraic sheaf gluing on relative two-piece Laurent covers.** For any affinoid subdomain
$V \subseteq \mathrm{Sp}(A)$ and section $f \in \mathcal{O}(V)$, compatible sections on
`relLaurentLe V f` and `relLaurentGe V f` glue uniquely to a section in `V.sections`. -/
theorem existsUnique_restrict_relLaurentPair (V : AffinoidSubdomain K A) (f : V.sections)
    (s₁ : (relLaurentLe V f).sections) (s₂ : (relLaurentGe V f).sections)
    (h : restrict (inf_le_left : relLaurentLe V f ⊓ relLaurentGe V f ≤ _) s₁ =
      restrict (inf_le_right : relLaurentLe V f ⊓ relLaurentGe V f ≤ _) s₂) :
    ∃! s : V.sections, restrict (relLaurentLe_le V f) s = s₁ ∧
      restrict (relLaurentGe_le V f) s = s₂ := by
  let _ : Fact (IsAffinoidAlgebra K V.sections) := ⟨V.isAffinoidAlgebra⟩
  have hinj := V.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out
  have hLePre : V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ⁻¹'
      (relLaurentLe V f : Set (MaximalSpectrum A)) =
      ((laurentLe f : AffinoidSubdomain K V.sections) : Set (MaximalSpectrum V.sections)) :=
    Set.preimage_image_eq _ hinj
  have hGePre : V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ⁻¹'
      (relLaurentGe V f : Set (MaximalSpectrum A)) =
      ((laurentGe f : AffinoidSubdomain K V.sections) : Set (MaximalSpectrum V.sections)) :=
    Set.preimage_image_eq _ hinj
  have hOvPre : V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ⁻¹'
      (↑(relLaurentLe V f ⊓ relLaurentGe V f) : Set (MaximalSpectrum A)) =
      (↑((laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f) :
        Set (MaximalSpectrum V.sections)) := by
    rw [coe_inf, Set.preimage_inter, hLePre, hGePre, coe_inf]
  have hMapLe : IsAffinoidSubdomainMap (restrict (relLaurentLe_le V f))
      ((laurentLe f : AffinoidSubdomain K V.sections) : Set (MaximalSpectrum V.sections)) :=
    hLePre ▸ isAffinoidSubdomainMap_restrict (relLaurentLe_le V f)
  have hMapGe : IsAffinoidSubdomainMap (restrict (relLaurentGe_le V f))
      ((laurentGe f : AffinoidSubdomain K V.sections) : Set (MaximalSpectrum V.sections)) :=
    hGePre ▸ isAffinoidSubdomainMap_restrict (relLaurentGe_le V f)
  have hOvLe : relLaurentLe V f ⊓ relLaurentGe V f ≤ V :=
    inf_le_left.trans (relLaurentLe_le V f)
  have hMapOv : IsAffinoidSubdomainMap (restrict hOvLe)
      (↑((laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f) :
        Set (MaximalSpectrum V.sections)) :=
    hOvPre ▸ isAffinoidSubdomainMap_restrict hOvLe
  let eLe := (laurentLe f : AffinoidSubdomain K V.sections).sectionsAlgEquiv hMapLe
  let eGe := (laurentGe f : AffinoidSubdomain K V.sections).sectionsAlgEquiv hMapGe
  let eOv := ((laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f).sectionsAlgEquiv hMapOv
  have sqLe := sectionsAlgEquiv_restrict
    (U := (laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f) (V := laurentLe f)
    inf_le_left hMapLe hMapOv (restrict (inf_le_left : relLaurentLe V f ⊓ relLaurentGe V f ≤ _))
    (restrict_comp _ _)
  have sqGe := sectionsAlgEquiv_restrict
    (U := (laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f) (V := laurentGe f)
    inf_le_right hMapGe hMapOv (restrict (inf_le_right : relLaurentLe V f ⊓ relLaurentGe V f ≤ _))
    (restrict_comp _ _)
  have hcompat :
      restrict (inf_le_left : (laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f ≤ _)
        (eLe.symm s₁) =
      restrict (inf_le_right : (laurentLe f : AffinoidSubdomain K V.sections) ⊓ laurentGe f ≤ _)
        (eGe.symm s₂) := by
    apply eOv.injective
    have h₁ : eOv (restrict _ (eLe.symm s₁)) =
        restrict (inf_le_left : relLaurentLe V f ⊓ relLaurentGe V f ≤ _) (eLe (eLe.symm s₁)) :=
      DFunLike.congr_fun sqLe (eLe.symm s₁)
    have h₂ : eOv (restrict _ (eGe.symm s₂)) =
        restrict (inf_le_right : relLaurentLe V f ⊓ relLaurentGe V f ≤ _) (eGe (eGe.symm s₂)) :=
      DFunLike.congr_fun sqGe (eGe.symm s₂)
    rw [eLe.apply_symm_apply] at h₁
    rw [eGe.apply_symm_apply] at h₂
    exact (h₁.trans h).trans h₂.symm
  obtain ⟨s, ⟨hs₁, hs₂⟩, huniq⟩ :=
    existsUnique_toSections_laurentPair f (eLe.symm s₁) (eGe.symm s₂) hcompat
  refine ⟨s, ⟨?_, ?_⟩, fun t ⟨ht₁, ht₂⟩ ↦ huniq t ⟨?_, ?_⟩⟩
  · simpa [eLe] using congrArg eLe hs₁
  · simpa [eGe] using congrArg eGe hs₂
  · simp [eLe, ← ht₁]
  · simp [eGe, ← ht₂]

private theorem isSheafFor_coverPresieve_pair
    {V U₁ U₂ : AffinoidSubdomain K A} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V)
    (hcov : ∀ x ∈ V, x ∈ U₁ ∨ x ∈ U₂)
    (hglue : ∀ (s₁ : U₁.sections) (s₂ : U₂.sections),
      restrict (inf_le_left : U₁ ⊓ U₂ ≤ U₁) s₁ = restrict (inf_le_right : U₁ ⊓ U₂ ≤ U₂) s₂ →
      ∃ s : V.sections, restrict h₁ s = s₁ ∧ restrict h₂ s = s₂) :
    Presieve.IsSheafFor (presheaf (K := K) (A := A) ⋙ forget (CommAlgCat.{u} K))
      (GTopology.coverPresieve V {U₁, U₂}) := by
  intro x hx
  have hsep : Presieve.IsSeparatedFor (presheaf (K := K) (A := A) ⋙ forget (CommAlgCat.{u} K))
      (GTopology.coverPresieve V {U₁, U₂}) := by
    apply isSeparatedFor_of_finite_cover (ι := Bool) (fun b ↦ cond b U₁ U₂)
      (fun b ↦ by cases b <;> assumption)
      (fun p hp ↦ (hcov p hp).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩))
    intro b
    cases b <;> simp
  let s₁ : U₁.sections := x (homOfLE h₁) (by simp)
  let s₂ : U₂.sections := x (homOfLE h₂) (by simp)
  have hcompat : restrict (inf_le_left : U₁ ⊓ U₂ ≤ U₁) s₁ =
      restrict (inf_le_right : U₁ ⊓ U₂ ≤ U₂) s₂ :=
    hx (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
      (by simp) (by simp) (Subsingleton.elim _ _)
  obtain ⟨s, hs₁, hs₂⟩ := hglue s₁ s₂ hcompat
  have hamalg : x.IsAmalgamation s := by
    intro W g hg
    have hg_mem : W ∈ ({U₁, U₂} : Set (AffinoidSubdomain K A)) :=
      (GTopology.coverPresieve_apply _ g).mp hg
    rcases hg_mem with rfl | rfl
    · have hg_eq : g = homOfLE h₁ := Subsingleton.elim _ _
      subst hg_eq
      exact hs₁
    · have hg_eq : g = homOfLE h₂ := Subsingleton.elim _ _
      subst hg_eq
      exact hs₂
  exact ⟨s, hamalg, fun t ht ↦ hsep x t s ht hamalg⟩

/-- **Categorical sheaf condition on relative two-piece Laurent covers.** For any affinoid subdomain
$V \subseteq \mathrm{Sp}(A)$ and $f \in \mathcal{O}(V)$, the underlying type-valued coordinate
presheaf is a sheaf for the covering presieve `GTopology.coverPresieve V {relLaurentLe V f,
relLaurentGe V f}`. -/
theorem isSheafFor_relLaurentPair (V : AffinoidSubdomain K A) (f : V.sections) :
    Presieve.IsSheafFor (presheaf (K := K) (A := A) ⋙ forget (CommAlgCat.{u} K))
      (GTopology.coverPresieve V {relLaurentLe V f, relLaurentGe V f}) := by
  refine isSheafFor_coverPresieve_pair (relLaurentLe_le V f) (relLaurentGe_le V f) ?_
    (fun s₁ s₂ h ↦ (existsUnique_restrict_relLaurentPair V f s₁ s₂ h).exists)
  intro x hx
  exact Set.mem_union _ _ _ |>.mp ((coe_relLaurentLe_union_relLaurentGe V f).symm ▸ hx)

/-- **Categorical sheaf condition on global two-piece Laurent covers.** For any $f \in A$, the
underlying type-valued coordinate presheaf is a sheaf for the covering presieve
`GTopology.coverPresieve ⊤ {laurentLe f, laurentGe f}`. -/
theorem isSheafFor_laurentPair (f : A) :
    Presieve.IsSheafFor (presheaf (K := K) (A := A) ⋙ forget (CommAlgCat.{u} K))
      (GTopology.coverPresieve ⊤ {laurentLe f, laurentGe f}) := by
  simpa only [top_relLaurentLe_toSections, top_relLaurentGe_toSections] using
    isSheafFor_relLaurentPair (⊤ : AffinoidSubdomain K A)
      ((⊤ : AffinoidSubdomain K A).toSections f)

end Subdomains

/-! ### Non-degeneracy witnesses on the univariate Tate algebra $T_1(K)$ -/

section TateFact

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Every finite-variable Tate algebra over $K$ carries a canonical `Fact (IsAffinoidAlgebra K _)`
witness. -/
theorem instFactIsAffinoidAlgebraTate {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  ⟨isAffinoidAlgebra_tate⟩

end TateFact

section TateWitness

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local instance instFactIsAffinoidAlgebraTateLocal {σ : Type*} [Finite σ] :
    Fact (IsAffinoidAlgebra K (IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ)))) :=
  instFactIsAffinoidAlgebraTate

private noncomputable def evalTateOne (a : K) (ha : ‖a‖ ≤ 1) :
    IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)) →ₐ[K] K where
  toRingHom := restrictedEval₂ (RingHom.id K) (fun _ ↦ a) (fun _ ↦ le_rfl) (fun _ ↦ ha)
  commutes' r := by simp

private noncomputable def tateOnePoint (a : K) (ha : ‖a‖ ≤ 1) :
    MaximalSpectrum (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  isAffinoidAlgebra_self.maximalSpectrumComap (evalTateOne a ha) ⟨⊥, Ideal.bot_isMaximal⟩

private theorem pointNorm_tateOnePoint_scaledX (a : K) (ha : ‖a‖ ≤ 1) (c : K) :
    pointNorm K (tateOnePoint a ha)
      (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩) = ‖c‖⁻¹ * ‖a‖ := by
  rw [tateOnePoint, isAffinoidAlgebra_self.pointNorm_maximalSpectrumComap]
  have hpt := pointNorm_algebraMap (A := K) (x := ⟨⊥, Ideal.bot_isMaximal⟩)
    (evalTateOne a ha
      (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩))
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hpt
  rw [hpt]
  simp [evalTateOne, map_mul]

/-- On the univariate Tate algebra $T_1(K) = K\langle X_0 \rangle$, for any $c \in K$, the lower
Laurent piece `laurentLe (c⁻¹ • X₀)` is nonempty (contains the origin $a = 0$). -/
theorem bot_lt_laurentLe_tate_scaledX (c : K) :
    (⊥ : AffinoidSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) <
      laurentLe (algebraMap K _ c⁻¹ * ⟨X 0, isRestricted_X _ 0⟩) := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hmem : tateOnePoint (0 : K) (by simp) ∈
      (laurentLe (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩) : AffinoidSubdomain K _) := by
    rw [mem_laurentLe, pointNorm_tateOnePoint_scaledX]
    simp
  rw [hbot] at hmem
  exact not_mem_empty isAffinoidAlgebra_tate _ hmem

/-- On $T_1(K) = K\langle X_0 \rangle$, for $c \in K$ with $0 < \|c\| < 1$, the lower Laurent piece
`laurentLe (c⁻¹ • X₀)` is strictly smaller than `⊤` (excludes the boundary point $a = 1$). -/
theorem laurentLe_tate_scaledX_lt_top {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ < 1) :
    (laurentLe (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩) :
      AffinoidSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : tateOnePoint (1 : K) (by simp) ∈
      (⊤ : AffinoidSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) :=
    SetLike.mem_coe.mp (by simp)
  rw [← htop, mem_laurentLe, pointNorm_tateOnePoint_scaledX] at hmem
  simp only [norm_one, mul_one] at hmem
  exact not_lt_of_ge hmem (one_lt_inv₀ hc₀ |>.mpr hc₁)

/-- On $T_1(K) = K\langle X_0 \rangle$, for $c \in K$ with $0 < \|c\| \le 1$, the upper Laurent
piece `laurentGe (c⁻¹ • X₀)` is nonempty (contains $a = 1$). -/
theorem bot_lt_laurentGe_tate_scaledX {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ ≤ 1) :
    (⊥ : AffinoidSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) <
      laurentGe (algebraMap K _ c⁻¹ * ⟨X 0, isRestricted_X _ 0⟩) := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hmem : tateOnePoint (1 : K) (by simp) ∈
      (laurentGe (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩) : AffinoidSubdomain K _) := by
    rw [mem_laurentGe, pointNorm_tateOnePoint_scaledX]
    simp only [norm_one, mul_one]
    exact (one_le_inv₀ hc₀).mpr hc₁
  rw [hbot] at hmem
  exact not_mem_empty isAffinoidAlgebra_tate _ hmem

/-- On $T_1(K) = K\langle X_0 \rangle$, for any $c \in K$, the upper Laurent piece
`laurentGe (c⁻¹ • X₀)` is strictly smaller than `⊤` (excludes $a = 0$). -/
theorem laurentGe_tate_scaledX_lt_top (c : K) :
    (laurentGe (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩) :
      AffinoidSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : tateOnePoint (0 : K) (by simp) ∈
      (⊤ : AffinoidSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) :=
    SetLike.mem_coe.mp (by simp)
  rw [← htop, mem_laurentGe, pointNorm_tateOnePoint_scaledX] at hmem
  norm_num at hmem

/-- On $T_1(K) = K\langle X_0 \rangle$, for $c \in K$ with $0 < \|c\| \le 1$, the overlap Laurent
annulus `laurentEq (c⁻¹ • X₀)` is nonempty (contains $a = c$). -/
theorem laurentEq_tate_scaledX_ne_bot {c : K} (hc₀ : 0 < ‖c‖) (hc₁ : ‖c‖ ≤ 1) :
    (laurentEq (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩) :
      AffinoidSubdomain K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)))) ≠ ⊥ := by
  intro hbot
  have hmem : tateOnePoint c hc₁ ∈
      (laurentEq (algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))) c⁻¹ *
        ⟨X 0, isRestricted_X _ 0⟩) : AffinoidSubdomain K _) := by
    rw [mem_laurentEq, pointNorm_tateOnePoint_scaledX, inv_mul_cancel₀ hc₀.ne']
  rw [hbot] at hmem
  exact not_mem_empty isAffinoidAlgebra_tate _ hmem

end TateWitness

end PaperLib.AffinoidSubdomain
