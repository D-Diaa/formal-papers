module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovClassification
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.FlagVariety.BrionVinberg
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.LittelmannProof

/-!
# Littelmann--Stembridge Classification of Spherical Symmetric Double Flag Varieties

This module exports the Littelmann--Stembridge / Magyar--Weyman--Zelevinsky classification of
proper parabolic subgroups $P_J \subsetneq G_D$ whose symmetric double flag variety
$(G_D / P_J) \times (G_D / P_J)$ admits an open diagonal $B$-orbit over an algebraically closed
field of characteristic zero for `TauCeti.DynkinType.ChevalleyDatum`, proved unconditionally under
standard Lean axioms via `PaperLib.AlgebraicGeometry.SphericalFlagVariety.LittelmannProof`,
together with
its consequences:
- consequences under standard Lean axioms: maximal-parabolic specialization, automatic maximality
  of spherical
  symmetric double flags, exact equivalence with Popov's generic $3$-transitivity for maximal
  parabolics (via `PopovClassification`, also proved under standard Lean axioms), Bourbaki
  diagram-opposition
  invariance, and non-existence in types $E_8$, $F_4$, and $G_2$;
- `@[megatheorem_corollary]` consequences depending on
  `PaperLib.AlgebraicGeometry.FlagVariety.BrionVinberg`'s megatheorem
  `PaperLib.AlgebraicGeometry.FlagVariety.brion_vinberg_multipleFlag_finite_borel_orbits`:
  double-flag sphericity and triple-flag $G$-orbit finiteness for spherical maximal parabolics
  and for type-$A_l$ Grassmannians.

Under standard Lean axioms, root-combinatorial table predicates and finite-field sharpness
witnesses live in
`PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable` and
`PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic`.

## Main declarations

Under `TauCeti.DynkinType.ChevalleyDatum`:
- Under standard Lean axioms, classification and core consequences (unmarked):
  `littelmann_stembridge_spherical_doubleFlag_iff`,
  `hasOpenBorelDoubleFlagOrbit_maximal_iff`,
  `isMaximalParabolicSubset_of_hasOpenBorelDoubleFlagOrbit`,
  `hasOpenBorelDoubleFlagOrbit_iff_isMaximal_and_genericThreeTransitive`,
  `hasOpenBorelDoubleFlagOrbit_maximal_diagramOpposition_iff`,
  `not_hasOpenBorelDoubleFlagOrbit_of_E8_F4_G2`.
- Brion--Vinberg `@[megatheorem_corollary]` consequences (depending on
  `PaperLib.AlgebraicGeometry.FlagVariety.brion_vinberg_multipleFlag_finite_borel_orbits`):
  `isSphericalDoubleFlag_and_finite_tripleFlagOrbit_of_inSphericalMaximalList`,
  `hasOpenBorelDoubleFlagOrbit_A_maximal`.
-/

public section

universe u

open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

namespace TauCeti.DynkinType.ChevalleyDatum

/-! ### Littelmann--Stembridge Classification and Core Corollaries -/

section CoreClassification

/-- **Littelmann--Stembridge classification of spherical symmetric double flag varieties**
(P. Littelmann, *J. Algebra* 166, 1994; P. Magyar, J. Weyman, and A. Zelevinsky, *Adv. Math.* 141,
1999; J. R. Stembridge, *Represent. Theory* 7, 2003): over an algebraically closed field $K$ of
characteristic $0$, for a split simple Chevalley group $G_D$ of valid Dynkin type $t$ and a proper
standard parabolic index set $J \ne \mathrm{univ}$, the Borel subgroup $B(K)$ has a dense open
diagonal orbit on $(G_D(K) / P_J(K)) \times (G_D(K) / P_J(K))$ if and only if $J = \{i\}^c$ is a
maximal parabolic subset whose omitted Bourbaki node $i + 1$ lies in `InSphericalMaximalList`. -/
theorem littelmann_stembridge_spherical_doubleFlag_iff
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ) :
    HasOpenBorelDoubleFlagOrbit D K J J ↔
      ∃ i : Fin t.rank, J = {i}ᶜ ∧ t.InSphericalMaximalList (i.1 + 1) :=
  D.littelmann_stembridge_spherical_doubleFlag_iff_proof K hJ

/-- Over an algebraically closed field $K$ of characteristic $0$, for a Chevalley datum `D` of
valid Dynkin type $t$ and a node $i : \mathrm{Fin}\ t.\mathrm{rank}$, the Borel subgroup $B(K)$ has
a dense open diagonal orbit on the symmetric maximal double flag variety
$(G_D(K) / P_{\{i\}^c}(K))^2$ if and only if $(t, i + 1)$ lies in the Littelmann--Stembridge
spherical maximal parabolic list. -/
theorem hasOpenBorelDoubleFlagOrbit_maximal_iff
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin t.rank) :
    HasOpenBorelDoubleFlagOrbit D K ({i}ᶜ) ({i}ᶜ) ↔
      t.InSphericalMaximalList (i.1 + 1) := by
  rw [D.littelmann_stembridge_spherical_doubleFlag_iff K
    (ne_univ_of_isMaximalParabolicSubset (isMaximalParabolicSubset_compl_singleton i))]
  refine ⟨fun ⟨j, hij, hj⟩ ↦ ?_, fun hi ↦ ⟨i, rfl, hi⟩⟩
  obtain rfl := compl_singleton_eq_iff.mp hij
  exact hj

/-- Over an algebraically closed field $K$ of characteristic $0$, every proper standard parabolic
index set $J \ne \mathrm{univ}$ whose symmetric double flag variety $(G_D(K) / P_J(K))^2$ admits a
dense open diagonal $B(K)$-orbit must be a maximal parabolic subset. -/
theorem isMaximalParabolicSubset_of_hasOpenBorelDoubleFlagOrbit
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ)
    (h : HasOpenBorelDoubleFlagOrbit D K J J) :
    IsMaximalParabolicSubset J := by
  obtain ⟨i, rfl, _⟩ := (D.littelmann_stembridge_spherical_doubleFlag_iff K hJ).mp h
  exact isMaximalParabolicSubset_compl_singleton i

/-- **Bridge between Littelmann--Stembridge and Popov**: over an algebraically closed field $K$ of
characteristic $0$, a proper standard parabolic index set $J \ne \mathrm{univ}$ has a dense open
diagonal $B(K)$-orbit on $(G_D(K) / P_J(K))^2$ if and only if $J$ is maximal parabolic and
$G_D(K)$ acts generically $3$-transitively on $G_D(K) / P_J(K)$. -/
theorem hasOpenBorelDoubleFlagOrbit_iff_isMaximal_and_genericThreeTransitive
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ) :
    HasOpenBorelDoubleFlagOrbit D K J J ↔
      IsMaximalParabolicSubset J ∧ IsGenericallyTransitiveOnFlag D K J 3 := by
  constructor
  · intro h
    exact ⟨D.isMaximalParabolicSubset_of_hasOpenBorelDoubleFlagOrbit hJ h,
      isGenericallyTransitiveOnFlag_three_of_hasOpenBorelDoubleFlagOrbit D h⟩
  · rintro ⟨⟨i, rfl⟩, hgen⟩
    exact (D.hasOpenBorelDoubleFlagOrbit_maximal_iff K i).mpr
      ((D.isGenericallyTransitiveOnFlag_maximal_three_iff_inSphericalMaximalList K i).mp hgen)

/-- Existence of a dense open diagonal $B(K)$-orbit on a symmetric maximal double flag variety over
an algebraically closed characteristic-$0$ field $K$ is invariant under the Bourbaki Dynkin diagram
opposition involution $-w_0$. -/
theorem hasOpenBorelDoubleFlagOrbit_maximal_diagramOpposition_iff
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin t.rank) :
    HasOpenBorelDoubleFlagOrbit D K ({t.diagramOpposition i}ᶜ) ({t.diagramOpposition i}ᶜ) ↔
      HasOpenBorelDoubleFlagOrbit D K ({i}ᶜ) ({i}ᶜ) := by
  rw [D.hasOpenBorelDoubleFlagOrbit_maximal_iff K _,
    D.hasOpenBorelDoubleFlagOrbit_maximal_iff K i,
    inSphericalMaximalList_diagramOpposition_iff]

end CoreClassification

/-! ### Double-Flag Sphericity, Triple-Flag Orbit Finiteness, and Family Specializations -/

section OrbitFinitenessAndFamilies

/-- Over an algebraically closed field $K$ of characteristic $0$, every maximal-parabolic node
$(t, i + 1)$ in the Littelmann--Stembridge spherical list yields both a spherical symmetric double
flag space $(G_D(K) / P_{\{i\}^c}(K))^2$ and finitely many diagonal $G_D(K)$-orbits on the triple
flag space $(G_D(K) / P_{\{i\}^c}(K))^3$. Depends on Brion--Vinberg orbit finiteness. -/
@[megatheorem_corollary]
theorem isSphericalDoubleFlag_and_finite_tripleFlagOrbit_of_inSphericalMaximalList
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i : Fin t.rank} (hi : t.InSphericalMaximalList (i.1 + 1)) :
    IsSphericalDoubleFlag D K ({i}ᶜ) ({i}ᶜ) ∧
      Finite (MulAction.orbitRel.Quotient (D.points K)
        (Fin 3 → D.points K ⧸ D.standardParabolic K ({i}ᶜ))) := by
  have hsph : IsSphericalDoubleFlag D K ({i}ᶜ) ({i}ᶜ) :=
    PaperLib.AlgebraicGeometry.FlagVariety.isSphericalDoubleFlag_of_hasOpenBorelDoubleFlagOrbit D
      ((D.hasOpenBorelDoubleFlagOrbit_maximal_iff K i).mpr hi)
  exact ⟨hsph, finite_tripleFlagOrbit_of_isSphericalDoubleFlag D hsph⟩

/-- Over an algebraically closed field $K$ of characteristic $0$, in type $A_l$ ($l \ge 1$), every
maximal-parabolic flag variety (Grassmannian $\mathrm{Gr}(i + 1, l + 1)$) admits a dense open
diagonal $B(K)$-orbit on $(G_D(K) / P_{\{i\}^c}(K))^2$, hence is double-flag spherical and has
finitely many diagonal $G_D(K)$-orbits on its triple flag space. Depends on Brion--Vinberg orbit
finiteness. -/
@[megatheorem_corollary]
theorem hasOpenBorelDoubleFlagOrbit_A_maximal
    {l : ℕ} {ht : (DynkinType.A l).Valid} (D : ChevalleyDatum (.A l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin (DynkinType.A l).rank) :
    HasOpenBorelDoubleFlagOrbit D K ({i}ᶜ) ({i}ᶜ) ∧
      IsSphericalDoubleFlag D K ({i}ᶜ) ({i}ᶜ) ∧
      Finite (MulAction.orbitRel.Quotient (D.points K)
        (Fin 3 → D.points K ⧸ D.standardParabolic K ({i}ᶜ))) := by
  have hi : (DynkinType.A l).InSphericalMaximalList (i.1 + 1) :=
    (inSphericalMaximalList_A l (i.1 + 1)).mpr ⟨valid_A.mp ht, Nat.succ_pos _, i.isLt⟩
  exact ⟨(D.hasOpenBorelDoubleFlagOrbit_maximal_iff K i).mpr hi,
    D.isSphericalDoubleFlag_and_finite_tripleFlagOrbit_of_inSphericalMaximalList K hi⟩

/-- Over an algebraically closed field $K$ of characteristic $0$, in types $E_8$, $F_4$, and $G_2$,
no proper standard parabolic subgroup ($J \ne \mathrm{univ}$) admits a dense open diagonal
$B(K)$-orbit on $(G_D(K) / P_J(K))^2$. -/
theorem not_hasOpenBorelDoubleFlagOrbit_of_E8_F4_G2
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (htype : t = .E8 ∨ t = .F4 ∨ t = .G2)
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ) :
    ¬ HasOpenBorelDoubleFlagOrbit D K J J := by
  intro h
  obtain ⟨_, _, hi⟩ := (D.littelmann_stembridge_spherical_doubleFlag_iff K hJ).mp h
  rcases htype with rfl | rfl | rfl
  · exact not_inSphericalMaximalList_E8 _ hi
  · exact not_inSphericalMaximalList_F4 _ hi
  · exact not_inSphericalMaximalList_G2 _ hi

end OrbitFinitenessAndFamilies

end TauCeti.DynkinType.ChevalleyDatum
