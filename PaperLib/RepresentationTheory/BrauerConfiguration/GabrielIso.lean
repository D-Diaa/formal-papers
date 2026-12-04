module

public import PaperLib.RepresentationTheory.BrauerConfiguration.Basis
public import PaperLib.RepresentationTheory.BrauerConfiguration.FullAlgebra
public import Mathlib.Algebra.DualNumber
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-!
# The Gabriel Presentation Isomorphism and Degenerate Dual-Number Collapse

This module proves the core algebraic parts (b) and (c) of the unpruned Brauer presentation theorem
for a Brauer configuration $\Gamma$ on a finite angle type $H$ over any commutative ring $k$:

1. **Core Gabriel Presentation Isomorphism (`[Γ.IsNondegenerate]`)**:
   - The wide subquiver inclusion $Q_\Gamma \hookrightarrow \widetilde{Q}_\Gamma$ descends to a
     canonical $k$-algebra homomorphism
     `BrauerConfiguration.toFullBrauerAlgHom` ($\Phi_\Gamma : \Lambda_\Gamma(k) \toₐ[k]
     \widetilde{\Lambda}_\Gamma(k)$).
   - Sending $\widetilde{e}_U \mapsto \overline{e}_U$ ($U \in \Gamma_1$),
     $\widetilde{\alpha}_h \mapsto \overline{\alpha}_h$ ($s(h)$ non-truncated), and
     $\widetilde{\alpha}_h \mapsto \overline{C}_{[h]}$ ($s(h)$ truncated) defines a path-algebra
     homomorphism `BrauerConfiguration.fromFullPathAlgHom` ($\widetilde{\Psi}_\Gamma :
     k \widetilde{Q}_\Gamma \toₐ[k] \Lambda_\Gamma(k)$) carrying every unpruned special cycle
     $\widetilde{C}_h$ to $\overline{C}_{[h]}$ and annihilating $\widetilde{I}_\Gamma$, hence
     descending to `BrauerConfiguration.fromFullBrauerAlgHom` ($\Psi_\Gamma :
     \widetilde{\Lambda}_\Gamma(k) \toₐ[k] \Lambda_\Gamma(k)$).
   - $\Psi_\Gamma$ and $\Phi_\Gamma$ are mutually inverse, bundling into the canonical $k$-algebra
     isomorphism `BrauerConfiguration.fullBrauerAlgEquiv` ($\widetilde{\Lambda}_\Gamma(k) \simeqₐ[k]
     \Lambda_\Gamma(k)$) and transporting module freeness, module finiteness, and the free $k$-rank
     formulas to $\widetilde{\Lambda}_\Gamma(k)$.
2. **Degenerate Single-Polygon All-Truncated Dual-Number Collapse**:
   - Without assuming nondegeneracy, whenever $\Gamma_1$ is a singleton (`[Subsingleton Γ.Polygon]`
     or `Nat.card Γ.Polygon = 1`) and $\ell(h) = 1$ for every $h \in H$, sending the unique vertex
     idempotent to $1$ and every arrow $\widetilde{\alpha}_h$ to $\varepsilon$ induces a canonical
     $k$-algebra isomorphism `BrauerConfiguration.fullBrauerAlgEquivDualNumber`
     ($\widetilde{\Lambda}_\Gamma(k) \simeqₐ[k] k[\varepsilon] / (\varepsilon^2)$), instantiated on
     `allTruncatedEdgeBrauerConfig`.

## Main declarations

- `BrauerConfiguration.toFullBrauerAlgHom`, `BrauerConfiguration.fromFullPathAlgHom`,
  `BrauerConfiguration.fromFullBrauerAlgHom`, `BrauerConfiguration.fullBrauerAlgEquiv`:
  canonical mutually inverse $k$-algebra homomorphisms and Gabriel presentation isomorphism
  $\widetilde{\Lambda}_\Gamma(k) \simeqₐ[k] \Lambda_\Gamma(k)$ for nondegenerate $\Gamma$.
- `BrauerConfiguration.instModuleFreeFullBrauerAlgebra`,
  `BrauerConfiguration.instModuleFiniteFullBrauerAlgebra`,
  `BrauerConfiguration.finrank_fullBrauerAlgebra`,
  `BrauerConfiguration.finrank_fullBrauerAlgebra_of_isBrauerGraph`: transported module freeness,
  finiteness, and free $k$-rank formulas on $\widetilde{\Lambda}_\Gamma(k)$.
- `BrauerConfiguration.toDualNumberAlgHom`, `BrauerConfiguration.fromDualNumberAlgHom`,
  `BrauerConfiguration.fullBrauerAlgEquivDualNumber`,
  `BrauerConfiguration.fullBrauerAlgEquivDualNumberOfCardOne`,
  `BrauerConfiguration.allTruncatedEdgeFullBrauerAlgEquivDualNumber`: degenerate single-polygon
  all-truncated isomorphism $\widetilde{\Lambda}_\Gamma(k) \simeqₐ[k] \mathrm{DualNumber}\, k$ and
  concrete non-vacuity specialization.
-/

@[expose] public section

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

section WideInclusionQuotientMap
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- Canonical $k$-algebra homomorphism $\Phi_\Gamma : \Lambda_\Gamma(k) \toₐ[k]
\widetilde{\Lambda}_\Gamma(k)$ induced on Brauer quotients by the wide subquiver inclusion
$Q_\Gamma \hookrightarrow \widetilde{Q}_\Gamma$. -/
noncomputable def toFullBrauerAlgHom : Γ.BrauerAlgebra k →ₐ[k] Γ.FullBrauerAlgebra k :=
  Ideal.Quotient.liftₐ (Γ.brauerIdeal k)
    ((Γ.mkQFullBrauerAlgebra k).comp (Γ.toFullPathAlgHom k))
    (fun _ hx ↦ (Γ.mkQFullBrauerAlgebra_eq_zero_iff k).mpr
      (Γ.brauerIdeal_le_comap_toFullPathAlgHom k hx))

/-- Definitional unfolding of `BrauerConfiguration.toFullBrauerAlgHom`. -/
lemma toFullBrauerAlgHom_def :
    Γ.toFullBrauerAlgHom k =
      Ideal.Quotient.liftₐ (Γ.brauerIdeal k)
        ((Γ.mkQFullBrauerAlgebra k).comp (Γ.toFullPathAlgHom k))
        (fun _ hx ↦ (Γ.mkQFullBrauerAlgebra_eq_zero_iff k).mpr
          (Γ.brauerIdeal_le_comap_toFullPathAlgHom k hx)) := rfl

/-- Evaluation of `BrauerConfiguration.toFullBrauerAlgHom` on a quotient class
`Γ.mkQBrauerAlgebra k x`. -/
@[simp, grind =] lemma toFullBrauerAlgHom_mkQBrauerAlgebra
    (x : pathAlgebra k Γ.QuiverVertex) :
    Γ.toFullBrauerAlgHom k (Γ.mkQBrauerAlgebra k x) =
      Γ.mkQFullBrauerAlgebra k (Γ.toFullPathAlgHom k x) := rfl

/-- `BrauerConfiguration.toFullBrauerAlgHom` maps $\overline{e}_U$ to $\widetilde{e}_U$. -/
@[simp, grind =] lemma toFullBrauerAlgHom_vertexIdem (U : Γ.Polygon) :
    Γ.toFullBrauerAlgHom k (Γ.vertexIdem k U) = Γ.fullVertexIdem k U := by
  rw [vertexIdem_def, toFullBrauerAlgHom_mkQBrauerAlgebra, toFullPathAlgHom_vertexIdempotent,
    toFullPrefunctor_obj, fullVertexIdem_def]

/-- `BrauerConfiguration.toFullBrauerAlgHom` maps $\overline{\alpha}_h$ to
$\widetilde{\alpha}_h$. -/
@[simp, grind =] lemma toFullBrauerAlgHom_arrowElem (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.toFullBrauerAlgHom k (Γ.arrowElem k h ht) = Γ.fullArrowElem k h := by
  rw [arrowElem_def, toFullBrauerAlgHom_mkQBrauerAlgebra, Γ.toFullPathAlgHom_arrowOfAngle k h ht,
    fullArrowElem_def]

/-- `BrauerConfiguration.toFullBrauerAlgHom` maps $\overline{C(h, m)}$ to
$\overline{\widetilde{C}(h, m)}$. -/
@[simp, grind =] lemma toFullBrauerAlgHom_orbitElem (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h))
    (m : ℕ) :
    Γ.toFullBrauerAlgHom k (Γ.orbitElem k h ht m) =
      Γ.mkQFullBrauerAlgebra k (ofPath (Γ.fullOrbitTotalPath h m)) := by
  rw [orbitElem_def, toFullBrauerAlgHom_mkQBrauerAlgebra,
    Γ.toFullPathAlgHom_orbitTotalPath k h ht m]

/-- `BrauerConfiguration.toFullBrauerAlgHom` maps $\overline{C}_h$ to
$\overline{\widetilde{C}}_h$. -/
@[simp, grind =] lemma toFullBrauerAlgHom_specialCycleClass (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.toFullBrauerAlgHom k (Γ.specialCycleClass k h ht) =
      Γ.mkQFullBrauerAlgebra k (Γ.fullSpecialCycleElem k h) := by
  rw [specialCycleClass_def, toFullBrauerAlgHom_mkQBrauerAlgebra,
    Γ.toFullPathAlgHom_specialCycleElem k h ht]

/-- `BrauerConfiguration.toFullBrauerAlgHom` maps $\overline{C}_U$ to the unpruned special cycle
of the representative angle `Γ.repAngle U`. -/
@[simp, grind =] lemma toFullBrauerAlgHom_polygonSpecialCycle [Γ.IsNondegenerate]
    (U : Γ.Polygon) :
    Γ.toFullBrauerAlgHom k (Γ.polygonSpecialCycle k U) =
      Γ.mkQFullBrauerAlgebra k (Γ.fullSpecialCycleElem k (Γ.repAngle U)) := by
  rw [polygonSpecialCycle_def, toFullBrauerAlgHom_specialCycleClass]

/-- For every angle $h \in U$ (whether non-truncated or truncated), $\Phi_\Gamma(\overline{C}_U)$
equals the unpruned special-cycle coset $\overline{\widetilde{C}}_h$ in
$\widetilde{\Lambda}_\Gamma(k)$. -/
theorem toFullBrauerAlgHom_polygonSpecialCycle_eq_of_polygonOf_eq [Γ.IsNondegenerate]
    {U : Γ.Polygon} {h : H} (hp : Γ.polygonOf h = U) :
    Γ.toFullBrauerAlgHom k (Γ.polygonSpecialCycle k U) =
      Γ.mkQFullBrauerAlgebra k (Γ.fullSpecialCycleElem k h) := by
  rw [toFullBrauerAlgHom_polygonSpecialCycle]
  exact Γ.mkQFullBrauerAlgebra_fullSpecialCycleElem_eq k ((Γ.repAngle_polygonOf U).trans hp.symm)

/-- The polygon idempotents $u \mapsto \overline{e}_{u.\mathrm{polygon}}$ form a complete
orthogonal system of idempotents in $\Lambda_\Gamma(k)$ indexed by `Γ.FullQuiverVertex`. -/
lemma completeOrthogonalIdempotents_vertexIdem_full [Fintype Γ.FullQuiverVertex] :
    CompleteOrthogonalIdempotents (fun u : Γ.FullQuiverVertex ↦ Γ.vertexIdem k u.polygon) := by
  classical
  let _ := Fintype.ofFinite H
  refine ⟨⟨fun u ↦ Γ.vertexIdem_mul_self k u.polygon, fun u v huv ↦ ?_⟩, ?_⟩
  · exact Γ.vertexIdem_mul_of_ne k fun hp ↦ huv (FullQuiverVertex.ext hp)
  · rw [← Γ.sum_vertexIdem k]
    convert Equiv.sum_comp (FullQuiverVertex.equivPolygon Γ) (Γ.vertexIdem k) using 1
    congr 1

end WideInclusionQuotientMap

section CoreGabrielIsomorphism
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

private lemma vertexIdem_mul_arrowElem (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.vertexIdem k (Γ.polygonOf (Γ.σ h)) * Γ.arrowElem k h ht = Γ.arrowElem k h ht := by
  rw [← Γ.orbitElem_one k h ht, ← BasisIndex.toAlgebra_properOrbit k h 1 Nat.one_pos
    ((Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr ht) (ht := ht)]
  classical
  rw [Γ.vertexIdem_mul_toAlgebra k, BasisIndex.targetPolygon_properOrbit, pow_one, ite_eq_left rfl]

private lemma arrowElem_mul_vertexIdem (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.arrowElem k h ht * Γ.vertexIdem k (Γ.polygonOf h) = Γ.arrowElem k h ht := by
  rw [← Γ.orbitElem_one k h ht, ← BasisIndex.toAlgebra_properOrbit k h 1 Nat.one_pos
    ((Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr ht) (ht := ht)]
  classical
  rw [Γ.toAlgebra_mul_vertexIdem k, BasisIndex.sourcePolygon_properOrbit, ite_eq_left rfl]

private lemma vertexIdem_mul_polygonSpecialCycle (U : Γ.Polygon) :
    Γ.vertexIdem k U * Γ.polygonSpecialCycle k U = Γ.polygonSpecialCycle k U := by
  rw [← BasisIndex.toAlgebra_specialCycle]
  classical
  rw [Γ.vertexIdem_mul_toAlgebra k, BasisIndex.targetPolygon_specialCycle, ite_eq_left rfl]

private lemma polygonSpecialCycle_mul_vertexIdem (U : Γ.Polygon) :
    Γ.polygonSpecialCycle k U * Γ.vertexIdem k U = Γ.polygonSpecialCycle k U := by
  rw [← BasisIndex.toAlgebra_specialCycle]
  classical
  rw [Γ.toAlgebra_mul_vertexIdem k, BasisIndex.sourcePolygon_specialCycle, ite_eq_left rfl]

/-- Generator image of an unpruned arrow $\widetilde{\alpha} : u \to v$ in $\Lambda_\Gamma(k)$,
equal to $\overline{C}_{[\alpha.\mathrm{angle}]}$ when $s(\alpha.\mathrm{angle})$ is truncated and
$\overline{\alpha}_{\alpha.\mathrm{angle}}$ otherwise. -/
noncomputable def fromFullArrowImage {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    Γ.BrauerAlgebra k := by
  classical
  exact if ht : Γ.IsTruncated (Γ.s α.angle) then
    Γ.polygonSpecialCycle k (Γ.polygonOf α.angle)
  else
    Γ.arrowElem k α.angle ht

/-- Definitional unfolding of `BrauerConfiguration.fromFullArrowImage`. -/
lemma fromFullArrowImage_def {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    Γ.fromFullArrowImage k α = by
      classical
      exact if ht : Γ.IsTruncated (Γ.s α.angle) then
        Γ.polygonSpecialCycle k (Γ.polygonOf α.angle)
      else
        Γ.arrowElem k α.angle ht := rfl

/-- Evaluation of `BrauerConfiguration.fromFullArrowImage` on an arrow at a non-truncated
vertex. -/
@[grind =] lemma fromFullArrowImage_of_not_isTruncated {u v : Γ.FullQuiverVertex}
    (α : u ⟶ v) (ht : ¬ Γ.IsTruncated (Γ.s α.angle)) :
    Γ.fromFullArrowImage k α = Γ.arrowElem k α.angle ht := by
  classical
  rw [fromFullArrowImage_def]
  exact dite_eq_right ht

/-- Evaluation of `BrauerConfiguration.fromFullArrowImage` on an arrow at a truncated vertex. -/
@[grind =] lemma fromFullArrowImage_of_isTruncated {u v : Γ.FullQuiverVertex} (α : u ⟶ v)
    (ht : Γ.IsTruncated (Γ.s α.angle)) :
    Γ.fromFullArrowImage k α = Γ.polygonSpecialCycle k (Γ.polygonOf α.angle) := by
  classical
  rw [fromFullArrowImage_def]
  exact dite_eq_left ht

/-- Left target-idempotent compatibility of `BrauerConfiguration.fromFullArrowImage`. -/
lemma fromFullArrowImage_mul_left {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    Γ.vertexIdem k v.polygon * Γ.fromFullArrowImage k α = Γ.fromFullArrowImage k α := by
  have hv : v.polygon = Γ.polygonOf (Γ.σ α.angle) :=
    (congrArg FullQuiverVertex.polygon α.target_eq).symm
  rw [hv]
  by_cases ht : Γ.IsTruncated (Γ.s α.angle)
  · rw [Γ.fromFullArrowImage_of_isTruncated k α ht, Γ.σ_apply_eq_self_of_isTruncated ht]
    exact vertexIdem_mul_polygonSpecialCycle k Γ (Γ.polygonOf α.angle)
  · rw [Γ.fromFullArrowImage_of_not_isTruncated k α ht]
    exact vertexIdem_mul_arrowElem k Γ α.angle ht

/-- Right source-idempotent compatibility of `BrauerConfiguration.fromFullArrowImage`. -/
lemma fromFullArrowImage_mul_right {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    Γ.fromFullArrowImage k α * Γ.vertexIdem k u.polygon = Γ.fromFullArrowImage k α := by
  have hu : u.polygon = Γ.polygonOf α.angle :=
    (congrArg FullQuiverVertex.polygon α.source_eq).symm
  rw [hu]
  by_cases ht : Γ.IsTruncated (Γ.s α.angle)
  · rw [Γ.fromFullArrowImage_of_isTruncated k α ht]
    exact polygonSpecialCycle_mul_vertexIdem k Γ (Γ.polygonOf α.angle)
  · rw [Γ.fromFullArrowImage_of_not_isTruncated k α ht]
    exact arrowElem_mul_vertexIdem k Γ α.angle ht

/-- Unital $k$-algebra homomorphism $\widetilde{\Psi}_\Gamma : k \widetilde{Q}_\Gamma \toₐ[k]
\Lambda_\Gamma(k)$ sending $\widetilde{e}_U \mapsto \overline{e}_U$, non-truncated arrows
$\widetilde{\alpha}_h \mapsto \overline{\alpha}_h$, and truncated loops $\widetilde{\alpha}_h
\mapsto \overline{C}_{[h]}$. -/
noncomputable def fromFullPathAlgHom :
    pathAlgebra k Γ.FullQuiverVertex →ₐ[k] Γ.BrauerAlgebra k :=
  let _ := Fintype.ofFinite Γ.FullQuiverVertex
  liftAlgHomOfArrows k (fun u : Γ.FullQuiverVertex ↦ Γ.vertexIdem k u.polygon)
    (completeOrthogonalIdempotents_vertexIdem_full k Γ)
    (Γ.fromFullArrowImage k) (fromFullArrowImage_mul_left k Γ) (fromFullArrowImage_mul_right k Γ)

/-- Definitional unfolding of `BrauerConfiguration.fromFullPathAlgHom`. -/
lemma fromFullPathAlgHom_def :
    Γ.fromFullPathAlgHom k =
      let _ := Fintype.ofFinite Γ.FullQuiverVertex
      liftAlgHomOfArrows k (fun u : Γ.FullQuiverVertex ↦ Γ.vertexIdem k u.polygon)
        (completeOrthogonalIdempotents_vertexIdem_full k Γ)
        (Γ.fromFullArrowImage k) (fromFullArrowImage_mul_left k Γ)
        (fromFullArrowImage_mul_right k Γ) := rfl

/-- `BrauerConfiguration.fromFullPathAlgHom` sends `vertexIdempotent k u` to
`Γ.vertexIdem k u.polygon`. -/
@[simp, grind =] lemma fromFullPathAlgHom_vertexIdempotent (u : Γ.FullQuiverVertex) :
    Γ.fromFullPathAlgHom k (vertexIdempotent k u) = Γ.vertexIdem k u.polygon := by
  let _ := Fintype.ofFinite Γ.FullQuiverVertex
  rw [fromFullPathAlgHom_def, liftAlgHomOfArrows_vertexIdempotent]

/-- `BrauerConfiguration.fromFullPathAlgHom` sends `ofArrow α` to `Γ.fromFullArrowImage k α`. -/
lemma fromFullPathAlgHom_ofArrow {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    Γ.fromFullPathAlgHom k (ofArrow α) = Γ.fromFullArrowImage k α := by
  let _ := Fintype.ofFinite Γ.FullQuiverVertex
  rw [ofArrow_eq_ofPath, fromFullPathAlgHom_def, liftAlgHomOfArrows_ofPath_toPath]

/-- Evaluation of `BrauerConfiguration.fromFullPathAlgHom` on a non-truncated arrow `ofArrow α`. -/
lemma fromFullPathAlgHom_ofArrow_of_not_isTruncated {u v : Γ.FullQuiverVertex} (α : u ⟶ v)
    (ht : ¬ Γ.IsTruncated (Γ.s α.angle)) :
    Γ.fromFullPathAlgHom k (ofArrow α) = Γ.arrowElem k α.angle ht := by
  rw [fromFullPathAlgHom_ofArrow, Γ.fromFullArrowImage_of_not_isTruncated k α ht]

/-- Evaluation of `BrauerConfiguration.fromFullPathAlgHom` on a truncated arrow `ofArrow α`. -/
lemma fromFullPathAlgHom_ofArrow_of_isTruncated {u v : Γ.FullQuiverVertex} (α : u ⟶ v)
    (ht : Γ.IsTruncated (Γ.s α.angle)) :
    Γ.fromFullPathAlgHom k (ofArrow α) = Γ.polygonSpecialCycle k (Γ.polygonOf α.angle) := by
  rw [fromFullPathAlgHom_ofArrow, Γ.fromFullArrowImage_of_isTruncated k α ht]

/-- Evaluation of `BrauerConfiguration.fromFullPathAlgHom` on `ofArrow (Γ.fullArrowOfAngle h)`
when $s(h)$ is non-truncated. -/
lemma fromFullPathAlgHom_fullArrowOfAngle_of_not_isTruncated (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.fromFullPathAlgHom k (ofArrow (Γ.fullArrowOfAngle h)) = Γ.arrowElem k h ht :=
  Γ.fromFullPathAlgHom_ofArrow_of_not_isTruncated k (Γ.fullArrowOfAngle h) ht

/-- Evaluation of `BrauerConfiguration.fromFullPathAlgHom` on `ofArrow (Γ.fullArrowOfAngle h)`
when $s(h)$ is truncated. -/
lemma fromFullPathAlgHom_fullArrowOfAngle_of_isTruncated (h : H) (ht : Γ.IsTruncated (Γ.s h)) :
    Γ.fromFullPathAlgHom k (ofArrow (Γ.fullArrowOfAngle h)) =
      Γ.polygonSpecialCycle k (Γ.polygonOf h) :=
  Γ.fromFullPathAlgHom_ofArrow_of_isTruncated k (Γ.fullArrowOfAngle h) ht

/-- Evaluation of `BrauerConfiguration.fromFullPathAlgHom` on an unpruned orbit path
$\widetilde{C}(h, m)$ at a non-truncated vertex yields $\overline{C(h, m)}$. -/
lemma fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    Γ.fromFullPathAlgHom k (ofPath (Γ.fullOrbitTotalPath h m)) = Γ.orbitElem k h ht m := by
  induction m with
  | zero =>
    rw [Γ.ofPath_fullOrbitTotalPath_zero k h, fromFullPathAlgHom_vertexIdempotent,
      fullVertex_polygon, Γ.orbitElem_zero k h ht]
  | succ m ih =>
    rw [Γ.ofPath_fullOrbitTotalPath_succ k h m, map_mul, ih,
      Γ.fromFullPathAlgHom_fullArrowOfAngle_of_not_isTruncated k ((Γ.σ ^ m) h)
        (Γ.not_isTruncated_σ_pow ht m),
      Γ.orbitElem_succ k h ht m]

/-- For every angle $h \in H$ (both non-truncated and truncated), $\widetilde{\Psi}_\Gamma$ maps
the unpruned special $h$-cycle $\widetilde{C}_h$ to $\overline{C}_{[h]} \in \Lambda_\Gamma(k)$. -/
@[simp, grind =] theorem fromFullPathAlgHom_fullSpecialCycleElem (h : H) :
    Γ.fromFullPathAlgHom k (Γ.fullSpecialCycleElem k h) =
      Γ.polygonSpecialCycle k (Γ.polygonOf h) := by
  by_cases ht : Γ.IsTruncated (Γ.s h)
  · rw [Γ.fullSpecialCycleElem_of_isTruncated k ht,
      Γ.fromFullPathAlgHom_fullArrowOfAngle_of_isTruncated k h ht]
  · rw [fullSpecialCycleElem_def, fullSpecialCycleTotalPath_def,
      Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated k h ht,
      Γ.orbitElem_specialCycleLength k h ht, Γ.specialCycleClass_eq_polygonSpecialCycle k h ht]

/-- `BrauerConfiguration.fromFullPathAlgHom` annihilates every special-cycle equivalence generator
in $\widetilde{\rho}_\Gamma^{(1)}$. -/
theorem fromFullPathAlgHom_eq_zero_of_mem_fullBC1Set {r : pathAlgebra k Γ.FullQuiverVertex}
    (hr : r ∈ Γ.fullBC1Set k) : Γ.fromFullPathAlgHom k r = 0 := by
  obtain ⟨h, f, hp, rfl⟩ := (Γ.mem_fullBC1Set_iff k).mp hr
  rw [map_sub, fromFullPathAlgHom_fullSpecialCycleElem, fromFullPathAlgHom_fullSpecialCycleElem,
    hp, sub_self]

/-- `BrauerConfiguration.fromFullPathAlgHom` annihilates every non-subpath length-$2$ monomial
generator in $\widetilde{\rho}_\Gamma^{(2)}$. -/
theorem fromFullPathAlgHom_eq_zero_of_mem_fullBC2Set {r : pathAlgebra k Γ.FullQuiverVertex}
    (hr : r ∈ Γ.fullBC2Set k) : Γ.fromFullPathAlgHom k r = 0 := by
  obtain ⟨u, m, v, α, β, hnot, rfl⟩ := (Γ.mem_fullBC2Set_iff k).mp hr
  rw [← ofPath_mul_ofPath_of_comp, ← ofArrow_eq_ofPath, ← ofArrow_eq_ofPath, map_mul]
  rw [Γ.isSubpathOfFullSpecialCycle_iff] at hnot
  by_cases htα : Γ.IsTruncated (Γ.s α.angle)
  · rw [Γ.fromFullPathAlgHom_ofArrow_of_isTruncated k α htα]
    by_cases htβ : Γ.IsTruncated (Γ.s β.angle)
    · rw [Γ.fromFullPathAlgHom_ofArrow_of_isTruncated k β htβ,
        Γ.polygonSpecialCycle_mul_polygonSpecialCycle k]
    · rw [Γ.fromFullPathAlgHom_ofArrow_of_not_isTruncated k β htβ,
        Γ.arrowElem_mul_polygonSpecialCycle k]
  · rw [Γ.fromFullPathAlgHom_ofArrow_of_not_isTruncated k α htα]
    by_cases htβ : Γ.IsTruncated (Γ.s β.angle)
    · rw [Γ.fromFullPathAlgHom_ofArrow_of_isTruncated k β htβ,
        Γ.polygonSpecialCycle_mul_arrowElem k]
    · rw [Γ.fromFullPathAlgHom_ofArrow_of_not_isTruncated k β htβ]
      exact Γ.arrowElem_mul_arrowElem_eq_zero_of_ne k htα htβ (fun heq ↦ hnot ⟨heq, htα⟩)

/-- The unpruned Brauer ideal $\widetilde{I}_\Gamma$ lies in the kernel of
`BrauerConfiguration.fromFullPathAlgHom`. -/
theorem fullBrauerIdeal_le_ker_fromFullPathAlgHom :
    Γ.fullBrauerIdeal k ≤ RingHom.ker (Γ.fromFullPathAlgHom k).toRingHom := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine (Γ.forall_mem_fullBrauerIdeal_apply_eq_zero_iff k (Γ.fromFullPathAlgHom k)).mpr ?_ x hx
  rintro r (hr1 | hr2)
  · exact Γ.fromFullPathAlgHom_eq_zero_of_mem_fullBC1Set k hr1
  · exact Γ.fromFullPathAlgHom_eq_zero_of_mem_fullBC2Set k hr2

/-- Canonical $k$-algebra homomorphism $\Psi_\Gamma : \widetilde{\Lambda}_\Gamma(k) \toₐ[k]
\Lambda_\Gamma(k)$ descended from `BrauerConfiguration.fromFullPathAlgHom`. -/
noncomputable def fromFullBrauerAlgHom : Γ.FullBrauerAlgebra k →ₐ[k] Γ.BrauerAlgebra k :=
  Ideal.Quotient.liftₐ (Γ.fullBrauerIdeal k) (Γ.fromFullPathAlgHom k)
    (fun _ hx ↦ Γ.fullBrauerIdeal_le_ker_fromFullPathAlgHom k hx)

/-- Definitional unfolding of `BrauerConfiguration.fromFullBrauerAlgHom`. -/
lemma fromFullBrauerAlgHom_def :
    Γ.fromFullBrauerAlgHom k =
      Ideal.Quotient.liftₐ (Γ.fullBrauerIdeal k) (Γ.fromFullPathAlgHom k)
        (fun _ hx ↦ Γ.fullBrauerIdeal_le_ker_fromFullPathAlgHom k hx) := rfl

/-- Evaluation of `BrauerConfiguration.fromFullBrauerAlgHom` on a quotient class
`Γ.mkQFullBrauerAlgebra k x`. -/
@[simp, grind =] lemma fromFullBrauerAlgHom_mkQFullBrauerAlgebra
    (x : pathAlgebra k Γ.FullQuiverVertex) :
    Γ.fromFullBrauerAlgHom k (Γ.mkQFullBrauerAlgebra k x) = Γ.fromFullPathAlgHom k x := rfl

/-- `BrauerConfiguration.fromFullBrauerAlgHom` maps $\widetilde{e}_U$ to $\overline{e}_U$. -/
@[simp, grind =] lemma fromFullBrauerAlgHom_fullVertexIdem (U : Γ.Polygon) :
    Γ.fromFullBrauerAlgHom k (Γ.fullVertexIdem k U) = Γ.vertexIdem k U := by
  rw [fullVertexIdem_def, fromFullBrauerAlgHom_mkQFullBrauerAlgebra,
    fromFullPathAlgHom_vertexIdempotent]

/-- `BrauerConfiguration.fromFullBrauerAlgHom` maps $\widetilde{\alpha}_h$ to $\overline{\alpha}_h$
when $s(h)$ is non-truncated. -/
@[grind =] lemma fromFullBrauerAlgHom_fullArrowElem_of_not_isTruncated (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.fromFullBrauerAlgHom k (Γ.fullArrowElem k h) = Γ.arrowElem k h ht := by
  rw [fullArrowElem_def, fromFullBrauerAlgHom_mkQFullBrauerAlgebra,
    Γ.fromFullPathAlgHom_fullArrowOfAngle_of_not_isTruncated k h ht]

/-- `BrauerConfiguration.fromFullBrauerAlgHom` maps $\widetilde{\alpha}_h$ to $\overline{C}_{[h]}$
when $s(h)$ is truncated. -/
@[grind =] lemma fromFullBrauerAlgHom_fullArrowElem_of_isTruncated (h : H)
    (ht : Γ.IsTruncated (Γ.s h)) :
    Γ.fromFullBrauerAlgHom k (Γ.fullArrowElem k h) = Γ.polygonSpecialCycle k (Γ.polygonOf h) := by
  rw [fullArrowElem_def, fromFullBrauerAlgHom_mkQFullBrauerAlgebra,
    Γ.fromFullPathAlgHom_fullArrowOfAngle_of_isTruncated k h ht]

/-- Clean proper-orbit evaluation: for $0 < m < \ell(h)$, $\Psi_\Gamma$ carries the $m$-step
unpruned orbit coset $\overline{\widetilde{C}(h, m)}$ to the normal-form basis element
`(BasisIndex.properOrbit h m hm_pos hm_lt).toAlgebra k`. -/
@[grind =] theorem fromFullBrauerAlgHom_fullOrbit_of_lt
    (h : H) {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
    Γ.fromFullBrauerAlgHom k (Γ.mkQFullBrauerAlgebra k (ofPath (Γ.fullOrbitTotalPath h m))) =
      (BasisIndex.properOrbit h m hm_pos hm_lt).toAlgebra k := by
  let ht := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
  rw [fromFullBrauerAlgHom_mkQFullBrauerAlgebra,
    Γ.fromFullPathAlgHom_fullOrbitTotalPath_of_not_isTruncated k h ht m,
    BasisIndex.toAlgebra_properOrbit k h m hm_pos hm_lt (ht := ht)]

/-- `BrauerConfiguration.fromFullBrauerAlgHom` maps $\overline{\widetilde{C}}_h$ to
$\overline{C}_{[h]}$. -/
@[grind =] lemma fromFullBrauerAlgHom_mkQFullBrauerAlgebra_fullSpecialCycleElem (h : H) :
    Γ.fromFullBrauerAlgHom k (Γ.mkQFullBrauerAlgebra k (Γ.fullSpecialCycleElem k h)) =
      Γ.polygonSpecialCycle k (Γ.polygonOf h) := by
  rw [fromFullBrauerAlgHom_mkQFullBrauerAlgebra, fromFullPathAlgHom_fullSpecialCycleElem]

/-- Clean full-cycle evaluation: at $m = \ell(h)$, $\Psi_\Gamma$ carries the unpruned orbit coset
$\overline{\widetilde{C}(h, \ell(h))} = \overline{\widetilde{C}}_h$ to $\overline{C}_{[h]}$. -/
@[grind =] theorem fromFullBrauerAlgHom_fullOrbit_specialCycleLength (h : H) :
    Γ.fromFullBrauerAlgHom k
        (Γ.mkQFullBrauerAlgebra k (ofPath (Γ.fullOrbitTotalPath h (Γ.specialCycleLength h)))) =
      Γ.polygonSpecialCycle k (Γ.polygonOf h) := by
  rw [← fullSpecialCycleTotalPath_def, ← fullSpecialCycleElem_def,
    fromFullBrauerAlgHom_mkQFullBrauerAlgebra_fullSpecialCycleElem]

/-- $\Psi_\Gamma \circ \Phi_\Gamma = \mathrm{id}_{\Lambda_\Gamma(k)}$. -/
theorem fromFullBrauerAlgHom_comp_toFullBrauerAlgHom :
    (Γ.fromFullBrauerAlgHom k).comp (Γ.toFullBrauerAlgHom k) = AlgHom.id k (Γ.BrauerAlgebra k) := by
  refine Ideal.Quotient.algHom_ext k (algHom_ext_vertexIdempotent_ofArrow k (fun u ↦ ?_)
    fun {u v} α ↦ ?_)
  · change Γ.fromFullBrauerAlgHom k
        (Γ.toFullBrauerAlgHom k (Γ.mkQBrauerAlgebra k (vertexIdempotent k u))) =
      Γ.mkQBrauerAlgebra k (vertexIdempotent k u)
    rcases u with ⟨U⟩
    rw [← vertexIdem_def, toFullBrauerAlgHom_vertexIdem, fromFullBrauerAlgHom_fullVertexIdem]
  · change Γ.fromFullBrauerAlgHom k
        (Γ.toFullBrauerAlgHom k (Γ.mkQBrauerAlgebra k (ofArrow α))) =
      Γ.mkQBrauerAlgebra k (ofArrow α)
    rcases α with ⟨h, ht, rfl, rfl⟩
    rw [← arrowOfAngle_def, ← arrowElem_def, toFullBrauerAlgHom_arrowElem,
      fromFullBrauerAlgHom_fullArrowElem_of_not_isTruncated]

/-- $\Phi_\Gamma \circ \Psi_\Gamma = \mathrm{id}_{\widetilde{\Lambda}_\Gamma(k)}$. -/
theorem toFullBrauerAlgHom_comp_fromFullBrauerAlgHom :
    (Γ.toFullBrauerAlgHom k).comp (Γ.fromFullBrauerAlgHom k) =
      AlgHom.id k (Γ.FullBrauerAlgebra k) := by
  refine Ideal.Quotient.algHom_ext k (algHom_ext_vertexIdempotent_ofArrow k (fun u ↦ ?_)
    fun {u v} α ↦ ?_)
  · change Γ.toFullBrauerAlgHom k
        (Γ.fromFullBrauerAlgHom k (Γ.mkQFullBrauerAlgebra k (vertexIdempotent k u))) =
      Γ.mkQFullBrauerAlgebra k (vertexIdempotent k u)
    rcases u with ⟨U⟩
    rw [← fullVertexIdem_def, fromFullBrauerAlgHom_fullVertexIdem, toFullBrauerAlgHom_vertexIdem]
  · change Γ.toFullBrauerAlgHom k
        (Γ.fromFullBrauerAlgHom k (Γ.mkQFullBrauerAlgebra k (ofArrow α))) =
      Γ.mkQFullBrauerAlgebra k (ofArrow α)
    rcases α with ⟨h, rfl, rfl⟩
    rw [← fullArrowOfAngle_def, ← fullArrowElem_def]
    by_cases ht : Γ.IsTruncated (Γ.s h)
    · rw [Γ.fromFullBrauerAlgHom_fullArrowElem_of_isTruncated k h ht,
        Γ.toFullBrauerAlgHom_polygonSpecialCycle_eq_of_polygonOf_eq k rfl,
        Γ.fullSpecialCycleElem_of_isTruncated k ht, fullArrowElem_def]
    · rw [Γ.fromFullBrauerAlgHom_fullArrowElem_of_not_isTruncated k h ht,
        Γ.toFullBrauerAlgHom_arrowElem k h ht]

/-- **Gabriel Presentation Isomorphism for Brauer Configuration Algebras**: for any nondegenerate
Brauer configuration $\Gamma$ on a finite angle type $H$ and any commutative ring $k$, the unpruned
Brauer configuration algebra $\widetilde{\Lambda}_\Gamma(k)$ is canonically isomorphic as a
$k$-algebra to the admissible pruned Brauer configuration algebra $\Lambda_\Gamma(k)$ via
$\Psi_\Gamma$ and $\Phi_\Gamma$. -/
noncomputable def fullBrauerAlgEquiv : Γ.FullBrauerAlgebra k ≃ₐ[k] Γ.BrauerAlgebra k :=
  AlgEquiv.ofAlgHom (Γ.fromFullBrauerAlgHom k) (Γ.toFullBrauerAlgHom k)
    (Γ.fromFullBrauerAlgHom_comp_toFullBrauerAlgHom k)
    (Γ.toFullBrauerAlgHom_comp_fromFullBrauerAlgHom k)

/-- Definitional unfolding of `BrauerConfiguration.fullBrauerAlgEquiv`. -/
lemma fullBrauerAlgEquiv_def :
    Γ.fullBrauerAlgEquiv k =
      AlgEquiv.ofAlgHom (Γ.fromFullBrauerAlgHom k) (Γ.toFullBrauerAlgHom k)
        (Γ.fromFullBrauerAlgHom_comp_toFullBrauerAlgHom k)
        (Γ.toFullBrauerAlgHom_comp_fromFullBrauerAlgHom k) := rfl

/-- The forward algebra homomorphism underlying `BrauerConfiguration.fullBrauerAlgEquiv` is
`BrauerConfiguration.fromFullBrauerAlgHom`. -/
@[simp, grind =] lemma toAlgHom_fullBrauerAlgEquiv :
    (Γ.fullBrauerAlgEquiv k : Γ.FullBrauerAlgebra k →ₐ[k] Γ.BrauerAlgebra k) =
      Γ.fromFullBrauerAlgHom k := rfl

/-- The inverse algebra homomorphism underlying `BrauerConfiguration.fullBrauerAlgEquiv` is
`BrauerConfiguration.toFullBrauerAlgHom`. -/
@[simp, grind =] lemma symm_toAlgHom_fullBrauerAlgEquiv :
    ((Γ.fullBrauerAlgEquiv k).symm : Γ.BrauerAlgebra k →ₐ[k] Γ.FullBrauerAlgebra k) =
      Γ.toFullBrauerAlgHom k := rfl

/-- Evaluation of `BrauerConfiguration.fullBrauerAlgEquiv` agrees with
`BrauerConfiguration.fromFullBrauerAlgHom`. -/
@[simp, grind =] lemma fullBrauerAlgEquiv_apply (x : Γ.FullBrauerAlgebra k) :
    Γ.fullBrauerAlgEquiv k x = Γ.fromFullBrauerAlgHom k x := rfl

/-- Evaluation of `(BrauerConfiguration.fullBrauerAlgEquiv).symm` agrees with
`BrauerConfiguration.toFullBrauerAlgHom`. -/
@[simp, grind =] lemma fullBrauerAlgEquiv_symm_apply (y : Γ.BrauerAlgebra k) :
    (Γ.fullBrauerAlgEquiv k).symm y = Γ.toFullBrauerAlgHom k y := rfl

/-- `BrauerConfiguration.fullBrauerAlgEquiv` sends each unpruned vertex idempotent
$\widetilde{e}_U$ to the pruned vertex idempotent $e_U$. -/
@[grind =] lemma fullBrauerAlgEquiv_fullVertexIdem (U : Γ.Polygon) :
    Γ.fullBrauerAlgEquiv k (Γ.fullVertexIdem k U) = Γ.vertexIdem k U :=
  Γ.fromFullBrauerAlgHom_fullVertexIdem k U

/-- `BrauerConfiguration.fullBrauerAlgEquiv` sends each unpruned arrow coset
$\widetilde{\alpha}_h$ at a non-truncated vertex to the pruned arrow coset $\alpha_h$. -/
@[grind =] lemma fullBrauerAlgEquiv_fullArrowElem_of_not_isTruncated (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.fullBrauerAlgEquiv k (Γ.fullArrowElem k h) = Γ.arrowElem k h ht :=
  Γ.fromFullBrauerAlgHom_fullArrowElem_of_not_isTruncated k h ht

/-- `BrauerConfiguration.fullBrauerAlgEquiv` sends each unpruned truncated loop arrow coset
$\widetilde{\alpha}_h$ to the common special-cycle element of the polygon $[h]$. -/
@[grind =] lemma fullBrauerAlgEquiv_fullArrowElem_of_isTruncated (h : H)
    (ht : Γ.IsTruncated (Γ.s h)) :
    Γ.fullBrauerAlgEquiv k (Γ.fullArrowElem k h) = Γ.polygonSpecialCycle k (Γ.polygonOf h) :=
  Γ.fromFullBrauerAlgHom_fullArrowElem_of_isTruncated k h ht

/-- Over any commutative ring $k$, $\widetilde{\Lambda}_\Gamma(k)$ is a free $k$-module when
$\Gamma$ is nondegenerate on a finite angle type $H$. -/
instance instModuleFreeFullBrauerAlgebra : Module.Free k (Γ.FullBrauerAlgebra k) :=
  Module.Free.of_equiv (Γ.fullBrauerAlgEquiv k).symm.toLinearEquiv

/-- Over any commutative ring $k$, $\widetilde{\Lambda}_\Gamma(k)$ is a finitely generated
$k$-module when $\Gamma$ is nondegenerate on a finite angle type $H$. -/
instance instModuleFiniteFullBrauerAlgebra : Module.Finite k (Γ.FullBrauerAlgebra k) :=
  Module.Finite.equiv (Γ.fullBrauerAlgEquiv k).symm.toLinearEquiv

end CoreGabrielIsomorphism

section FullBrauerRankFormulas
variable (k : Type*) [CommRing k] [Nontrivial k] {H : Type*} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H)

/-- **Rank and dimension formula for unpruned Brauer configuration algebras**: over any nontrivial
commutative ring $k$, the free $k$-rank `Module.finrank` of $\widetilde{\Lambda}_\Gamma(k)$ equals
$2 |\Gamma_1| + \sum_{w \in \Gamma_0} \mathrm{val}(w)\bigl(\mathfrak{m}(w)\,\mathrm{val}(w) -
1\bigr)$ whenever $\Gamma$ is nondegenerate. -/
theorem finrank_fullBrauerAlgebra [DecidableRel Γ.ψ.r] [Γ.IsNondegenerate] :
    Module.finrank k (Γ.FullBrauerAlgebra k) =
      2 * Fintype.card Γ.Polygon + ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1) := by
  rw [(Γ.fullBrauerAlgEquiv k).toLinearEquiv.finrank_eq, Γ.finrank_brauerAlgebra k]

/-- **Unpruned Brauer graph algebra rank formula**: when $\Gamma$ is a Brauer graph on a finite
angle type $H$ and $k$ is any nontrivial commutative ring,
$\mathrm{finrank}_k\,\widetilde{\Lambda}_\Gamma(k) = \sum_{w \in \Gamma_0}
\mathfrak{m}(w)\,\mathrm{val}(w)^2$. -/
theorem finrank_fullBrauerAlgebra_of_isBrauerGraph [Γ.IsBrauerGraph] :
    Module.finrank k (Γ.FullBrauerAlgebra k) = ∑ w : Γ.Vertex, Γ.m w * Γ.valency w ^ 2 := by
  rw [(Γ.fullBrauerAlgEquiv k).toLinearEquiv.finrank_eq,
    Γ.finrank_brauerAlgebra_of_isBrauerGraph k]

end FullBrauerRankFormulas

section DegenerateDualNumberHelpers
variable (k : Type*) [CommRing k] {H : Type*} (Γ : BrauerConfiguration H)

/-- When $\Gamma$ has a single polygon (`[Subsingleton Γ.Polygon]`), the constant family $1$ in
`DualNumber k` indexed by `FullQuiverVertex` forms a complete system of orthogonal idempotents. -/
lemma completeOrthogonalIdempotents_one_full [Subsingleton Γ.Polygon]
    [Fintype Γ.FullQuiverVertex] :
    CompleteOrthogonalIdempotents (fun _ : Γ.FullQuiverVertex ↦ (1 : DualNumber k)) := by
  have hsub : Subsingleton Γ.FullQuiverVertex :=
    (FullQuiverVertex.equivPolygon Γ).injective.subsingleton
  refine ⟨⟨fun _ ↦ mul_one 1, fun u v huv ↦ absurd (hsub.elim u v) huv⟩, ?_⟩
  obtain ⟨U₀⟩ := Γ.polygon_nonempty
  have huniv : (Finset.univ : Finset Γ.FullQuiverVertex) = {⟨U₀⟩} := by
    ext u; simp [hsub.elim u ⟨U₀⟩]
  rw [huniv, Finset.sum_singleton]

private lemma ofArrow_eq_ofArrow_fullArrowOfAngle {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    (ofArrow α : pathAlgebra k Γ.FullQuiverVertex) = ofArrow (Γ.fullArrowOfAngle α.angle) := by
  rcases α with ⟨h, rfl, rfl⟩; rfl

end DegenerateDualNumberHelpers

section DegenerateDualNumberCollapse
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- Path-algebra homomorphism $k \widetilde{Q}_\Gamma \toₐ[k] \mathrm{DualNumber}\, k$ sending the
unique vertex idempotent to $1$ and every arrow to `DualNumber.eps`. -/
noncomputable def dualNumberPathAlgHom [Subsingleton Γ.Polygon] :
    pathAlgebra k Γ.FullQuiverVertex →ₐ[k] DualNumber k :=
  let _ := Fintype.ofFinite Γ.FullQuiverVertex
  liftAlgHomOfArrows k (fun _ : Γ.FullQuiverVertex ↦ (1 : DualNumber k))
    (completeOrthogonalIdempotents_one_full k Γ)
    (fun {_ _} _ ↦ DualNumber.eps) (fun _ ↦ one_mul _) (fun _ ↦ mul_one _)

/-- Definitional unfolding of `BrauerConfiguration.dualNumberPathAlgHom`. -/
lemma dualNumberPathAlgHom_def [Subsingleton Γ.Polygon] :
    Γ.dualNumberPathAlgHom k =
      let _ := Fintype.ofFinite Γ.FullQuiverVertex
      liftAlgHomOfArrows k (fun _ : Γ.FullQuiverVertex ↦ (1 : DualNumber k))
        (completeOrthogonalIdempotents_one_full k Γ)
        (fun {_ _} _ ↦ DualNumber.eps) (fun _ ↦ one_mul _) (fun _ ↦ mul_one _) := rfl

/-- `BrauerConfiguration.dualNumberPathAlgHom` sends each vertex idempotent to $1$. -/
@[simp, grind =] lemma dualNumberPathAlgHom_vertexIdempotent [Subsingleton Γ.Polygon]
    (u : Γ.FullQuiverVertex) :
    Γ.dualNumberPathAlgHom k (vertexIdempotent k u) = 1 := by
  let _ := Fintype.ofFinite Γ.FullQuiverVertex
  rw [dualNumberPathAlgHom_def, liftAlgHomOfArrows_vertexIdempotent]

/-- `BrauerConfiguration.dualNumberPathAlgHom` sends each single-arrow path to
`DualNumber.eps`. -/
@[simp, grind =] lemma dualNumberPathAlgHom_ofPath_toPath [Subsingleton Γ.Polygon]
    {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    Γ.dualNumberPathAlgHom k (ofPath ⟨u, v, α.toPath⟩) = DualNumber.eps := by
  let _ := Fintype.ofFinite Γ.FullQuiverVertex
  rw [dualNumberPathAlgHom_def, liftAlgHomOfArrows_ofPath_toPath]

/-- `BrauerConfiguration.dualNumberPathAlgHom` sends each arrow generator to `DualNumber.eps`. -/
@[grind =] lemma dualNumberPathAlgHom_ofArrow [Subsingleton Γ.Polygon]
    {u v : Γ.FullQuiverVertex} (α : u ⟶ v) :
    Γ.dualNumberPathAlgHom k (ofArrow α) = DualNumber.eps := by
  rw [ofArrow_eq_ofPath, dualNumberPathAlgHom_ofPath_toPath]

/-- In the degenerate single-polygon all-truncated case, the unpruned Brauer ideal
$\widetilde{I}_\Gamma$ lies in the kernel of `BrauerConfiguration.dualNumberPathAlgHom`. -/
lemma fullBrauerIdeal_le_ker_dualNumberPathAlgHom [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.fullBrauerIdeal k ≤ RingHom.ker (Γ.dualNumberPathAlgHom k).toRingHom := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine (Γ.forall_mem_fullBrauerIdeal_apply_eq_zero_iff k (Γ.dualNumberPathAlgHom k)).mpr ?_ x hx
  rintro r (hr1 | hr2)
  · obtain ⟨h, f, -, rfl⟩ := (Γ.mem_fullBC1Set_iff k).mp hr1
    have hth : Γ.IsTruncated (Γ.s h) := by
      rw [Γ.isTruncated_iff, ← Γ.specialCycleLength_apply, hall h]
    have htf : Γ.IsTruncated (Γ.s f) := by
      rw [Γ.isTruncated_iff, ← Γ.specialCycleLength_apply, hall f]
    rw [map_sub, Γ.fullSpecialCycleElem_of_isTruncated k hth,
      Γ.fullSpecialCycleElem_of_isTruncated k htf,
      dualNumberPathAlgHom_ofArrow, dualNumberPathAlgHom_ofArrow, sub_self]
  · obtain ⟨u, m, v, α, β, -, rfl⟩ := (Γ.mem_fullBC2Set_iff k).mp hr2
    rw [← ofPath_mul_ofPath_of_comp, ← ofArrow_eq_ofPath, ← ofArrow_eq_ofPath, map_mul,
      dualNumberPathAlgHom_ofArrow, dualNumberPathAlgHom_ofArrow, DualNumber.eps_mul_eps]

/-- Quotient-descended $k$-algebra homomorphism $\Theta : \widetilde{\Lambda}_\Gamma(k) \toₐ[k]
\mathrm{DualNumber}\, k$ in the degenerate single-polygon all-truncated case. -/
noncomputable def toDualNumberAlgHom [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.FullBrauerAlgebra k →ₐ[k] DualNumber k :=
  Ideal.Quotient.liftₐ (Γ.fullBrauerIdeal k) (Γ.dualNumberPathAlgHom k)
    (fun _ hx ↦ fullBrauerIdeal_le_ker_dualNumberPathAlgHom k Γ hall hx)

/-- Definitional unfolding of `BrauerConfiguration.toDualNumberAlgHom`. -/
lemma toDualNumberAlgHom_def [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.toDualNumberAlgHom k hall =
      Ideal.Quotient.liftₐ (Γ.fullBrauerIdeal k) (Γ.dualNumberPathAlgHom k)
        (fun _ hx ↦ fullBrauerIdeal_le_ker_dualNumberPathAlgHom k Γ hall hx) := rfl

/-- Evaluation of `BrauerConfiguration.toDualNumberAlgHom` on quotient cosets. -/
@[simp, grind =] lemma toDualNumberAlgHom_mkQFullBrauerAlgebra [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) (x : pathAlgebra k Γ.FullQuiverVertex) :
    Γ.toDualNumberAlgHom k hall (Γ.mkQFullBrauerAlgebra k x) = Γ.dualNumberPathAlgHom k x := rfl

/-- In the degenerate single-polygon all-truncated case, the product of any two arrow cosets in
$\widetilde{\Lambda}_\Gamma(k)$ vanishes. -/
lemma fullArrowElem_mul_fullArrowElem_eq_zero_of_all_one [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) (h₁ h₂ : H) :
    Γ.fullArrowElem k h₂ * Γ.fullArrowElem k h₁ = 0 := by
  have ht₁ : Γ.IsTruncated (Γ.s h₁) := by
    rw [Γ.isTruncated_iff, ← Γ.specialCycleLength_apply, hall h₁]
  have hvertex : Γ.fullVertex (Γ.σ h₁) = Γ.fullVertex h₂ :=
    FullQuiverVertex.ext (Subsingleton.elim _ _)
  let β : Γ.fullVertex (Γ.σ h₁) ⟶ Γ.fullVertex (Γ.σ h₂) := ⟨h₂, hvertex.symm, rfl⟩
  have hβ : (ofArrow β : pathAlgebra k Γ.FullQuiverVertex) = ofArrow (Γ.fullArrowOfAngle h₂) :=
    ofArrow_eq_ofArrow_fullArrowOfAngle k Γ β
  rw [fullArrowElem_def, fullArrowElem_def, ← hβ, ← map_mul, mkQFullBrauerAlgebra_eq_zero_iff]
  refine Γ.ofArrow_mul_ofArrow_mem_fullBrauerIdeal k (Γ.fullArrowOfAngle h₁) β ?_
  rw [Γ.isSubpathOfFullSpecialCycle_iff, fullArrowOfAngle_angle]
  exact fun ⟨_, hnt⟩ ↦ hnt ht₁

private lemma fullArrowElem_eq_of_all_one [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) (h f : H) :
    Γ.fullArrowElem k h = Γ.fullArrowElem k f := by
  have hth : Γ.IsTruncated (Γ.s h) := by
    rw [Γ.isTruncated_iff, ← Γ.specialCycleLength_apply, hall h]
  have htf : Γ.IsTruncated (Γ.s f) := by
    rw [Γ.isTruncated_iff, ← Γ.specialCycleLength_apply, hall f]
  rw [fullArrowElem_def, fullArrowElem_def, ← Γ.fullSpecialCycleElem_of_isTruncated k hth,
    ← Γ.fullSpecialCycleElem_of_isTruncated k htf]
  exact Γ.mkQFullBrauerAlgebra_fullSpecialCycleElem_eq k (Subsingleton.elim _ _)

private lemma fullVertexIdem_eq_one_of_subsingleton [Subsingleton Γ.Polygon] (U : Γ.Polygon) :
    Γ.fullVertexIdem k U = 1 := by
  classical
  let _ := Fintype.ofFinite H
  have huniv : (Finset.univ : Finset Γ.Polygon) = {U} := by
    ext V; simp [Subsingleton.elim V U]
  have hsum := Γ.sum_fullVertexIdem k
  rwa [huniv, Finset.sum_singleton] at hsum

/-- Inverse $k$-algebra homomorphism $\Xi : \mathrm{DualNumber}\, k \toₐ[k]
\widetilde{\Lambda}_\Gamma(k)$ sending `DualNumber.eps` to the common arrow coset
$\overline{\widetilde{\alpha}}_h$ in the degenerate single-polygon all-truncated case. -/
noncomputable def fromDualNumberAlgHom [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    DualNumber k →ₐ[k] Γ.FullBrauerAlgebra k :=
  let h₀ : H := Classical.choice Γ.nonempty
  DualNumber.lift ⟨(Algebra.ofId k (Γ.FullBrauerAlgebra k), Γ.fullArrowElem k h₀),
    fullArrowElem_mul_fullArrowElem_eq_zero_of_all_one k Γ hall h₀ h₀,
    fun a ↦ (Algebra.commutes a (Γ.fullArrowElem k h₀)).symm⟩

/-- Definitional unfolding of `BrauerConfiguration.fromDualNumberAlgHom`. -/
lemma fromDualNumberAlgHom_def [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.fromDualNumberAlgHom k hall =
      let h₀ : H := Classical.choice Γ.nonempty
      DualNumber.lift ⟨(Algebra.ofId k (Γ.FullBrauerAlgebra k), Γ.fullArrowElem k h₀),
        fullArrowElem_mul_fullArrowElem_eq_zero_of_all_one k Γ hall h₀ h₀,
        fun a ↦ (Algebra.commutes a (Γ.fullArrowElem k h₀)).symm⟩ := rfl

/-- `BrauerConfiguration.fromDualNumberAlgHom` maps `DualNumber.eps` to the arrow coset
$\overline{\widetilde{\alpha}}_h$ for every angle $h \in H$. -/
lemma fromDualNumberAlgHom_eps [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) (h : H) :
    Γ.fromDualNumberAlgHom k hall DualNumber.eps = Γ.fullArrowElem k h := by
  rw [fromDualNumberAlgHom_def, DualNumber.lift_apply_eps]
  exact fullArrowElem_eq_of_all_one k Γ hall _ h

/-- $\Theta \circ \Xi = \mathrm{id}_{\mathrm{DualNumber}\, k}$ in the degenerate single-polygon
all-truncated case. -/
lemma toDualNumberAlgHom_comp_fromDualNumberAlgHom [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    (Γ.toDualNumberAlgHom k hall).comp (Γ.fromDualNumberAlgHom k hall) =
      AlgHom.id k (DualNumber k) := by
  obtain ⟨h₀⟩ := Γ.nonempty
  refine DualNumber.algHom_ext ?_
  change Γ.toDualNumberAlgHom k hall (Γ.fromDualNumberAlgHom k hall DualNumber.eps) =
    DualNumber.eps
  rw [Γ.fromDualNumberAlgHom_eps k hall h₀, fullArrowElem_def,
    toDualNumberAlgHom_mkQFullBrauerAlgebra, dualNumberPathAlgHom_ofArrow]

/-- $\Xi \circ \Theta = \mathrm{id}_{\widetilde{\Lambda}_\Gamma(k)}$ in the degenerate
single-polygon all-truncated case. -/
lemma fromDualNumberAlgHom_comp_toDualNumberAlgHom [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    (Γ.fromDualNumberAlgHom k hall).comp (Γ.toDualNumberAlgHom k hall) =
      AlgHom.id k (Γ.FullBrauerAlgebra k) := by
  refine Ideal.Quotient.algHom_ext k (algHom_ext_vertexIdempotent_ofArrow k (fun u ↦ ?_)
    fun {u v} α ↦ ?_)
  · change Γ.fromDualNumberAlgHom k hall (Γ.dualNumberPathAlgHom k (vertexIdempotent k u)) =
      Γ.mkQFullBrauerAlgebra k (vertexIdempotent k u)
    rcases u with ⟨U⟩
    rw [dualNumberPathAlgHom_vertexIdempotent, map_one, ← fullVertexIdem_def,
      fullVertexIdem_eq_one_of_subsingleton k Γ U]
  · change Γ.fromDualNumberAlgHom k hall (Γ.dualNumberPathAlgHom k (ofArrow α)) =
      Γ.mkQFullBrauerAlgebra k (ofArrow α)
    rcases α with ⟨h, rfl, rfl⟩
    rw [dualNumberPathAlgHom_ofArrow, Γ.fromDualNumberAlgHom_eps k hall h, fullArrowElem_def,
      fullArrowOfAngle_def]

/-- **Degenerate Single-Polygon All-Truncated Dual-Number Collapse**: for any Brauer configuration
$\Gamma$ on a finite angle type $H$ with a single polygon (`[Subsingleton Γ.Polygon]`) and
$\ell(h) = 1$ for every $h \in H$, sending the unique vertex idempotent to $1$ and every arrow
$\widetilde{\alpha}_h$ to $\varepsilon$ induces a canonical $k$-algebra isomorphism
$\widetilde{\Lambda}_\Gamma(k) \simeqₐ[k] \mathrm{DualNumber}\, k$. -/
noncomputable def fullBrauerAlgEquivDualNumber [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.FullBrauerAlgebra k ≃ₐ[k] DualNumber k :=
  AlgEquiv.ofAlgHom (Γ.toDualNumberAlgHom k hall) (Γ.fromDualNumberAlgHom k hall)
    (toDualNumberAlgHom_comp_fromDualNumberAlgHom k Γ hall)
    (fromDualNumberAlgHom_comp_toDualNumberAlgHom k Γ hall)

/-- Definitional unfolding of `BrauerConfiguration.fullBrauerAlgEquivDualNumber`. -/
lemma fullBrauerAlgEquivDualNumber_def [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.fullBrauerAlgEquivDualNumber k hall =
      AlgEquiv.ofAlgHom (Γ.toDualNumberAlgHom k hall) (Γ.fromDualNumberAlgHom k hall)
        (toDualNumberAlgHom_comp_fromDualNumberAlgHom k Γ hall)
        (fromDualNumberAlgHom_comp_toDualNumberAlgHom k Γ hall) := rfl

/-- `BrauerConfiguration.fullBrauerAlgEquivDualNumber` maps the unique vertex idempotent
$\widetilde{e}_U$ to $1$. -/
@[simp, grind =] lemma fullBrauerAlgEquivDualNumber_fullVertexIdem [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) (U : Γ.Polygon) :
    Γ.fullBrauerAlgEquivDualNumber k hall (Γ.fullVertexIdem k U) = 1 := by
  rw [fullBrauerAlgEquivDualNumber_def, AlgEquiv.ofAlgHom_apply, fullVertexIdem_def,
    toDualNumberAlgHom_mkQFullBrauerAlgebra, dualNumberPathAlgHom_vertexIdempotent]

/-- `BrauerConfiguration.fullBrauerAlgEquivDualNumber` maps every arrow coset
$\widetilde{\alpha}_h$ to `DualNumber.eps`. -/
@[simp, grind =] lemma fullBrauerAlgEquivDualNumber_fullArrowElem [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) (h : H) :
    Γ.fullBrauerAlgEquivDualNumber k hall (Γ.fullArrowElem k h) = DualNumber.eps := by
  rw [fullBrauerAlgEquivDualNumber_def, AlgEquiv.ofAlgHom_apply, fullArrowElem_def,
    toDualNumberAlgHom_mkQFullBrauerAlgebra, dualNumberPathAlgHom_ofArrow]

/-- Under `BrauerConfiguration.fullBrauerAlgEquivDualNumber`, the inverse image of
`DualNumber.eps` equals $\overline{\widetilde{\alpha}}_h$ for every angle $h \in H$. -/
theorem fullBrauerAlgEquivDualNumber_symm_eps [Subsingleton Γ.Polygon]
    (hall : ∀ h : H, Γ.specialCycleLength h = 1) (h : H) :
    (Γ.fullBrauerAlgEquivDualNumber k hall).symm DualNumber.eps = Γ.fullArrowElem k h := by
  rw [fullBrauerAlgEquivDualNumber_def, AlgEquiv.ofAlgHom_symm_apply,
    Γ.fromDualNumberAlgHom_eps k hall h]

/-- Exact cardinality-hypothesis form of `BrauerConfiguration.fullBrauerAlgEquivDualNumber`
matching $|\Gamma_1| = 1$ (`Nat.card Γ.Polygon = 1`) and $\forall h \in H,\; \ell(h) = 1$. -/
noncomputable def fullBrauerAlgEquivDualNumberOfCardOne
    (hcard : Nat.card Γ.Polygon = 1) (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.FullBrauerAlgebra k ≃ₐ[k] DualNumber k :=
  let _ : Subsingleton Γ.Polygon := (Nat.card_eq_one_iff_unique.mp hcard).1
  Γ.fullBrauerAlgEquivDualNumber k hall

/-- Definitional unfolding of `BrauerConfiguration.fullBrauerAlgEquivDualNumberOfCardOne`. -/
lemma fullBrauerAlgEquivDualNumberOfCardOne_def
    (hcard : Nat.card Γ.Polygon = 1) (hall : ∀ h : H, Γ.specialCycleLength h = 1) :
    Γ.fullBrauerAlgEquivDualNumberOfCardOne k hcard hall =
      let _ : Subsingleton Γ.Polygon := (Nat.card_eq_one_iff_unique.mp hcard).1
      Γ.fullBrauerAlgEquivDualNumber k hall := rfl

/-- `BrauerConfiguration.fullBrauerAlgEquivDualNumberOfCardOne` maps the unique vertex idempotent
$\widetilde{e}_U$ to $1$. -/
@[simp, grind =] lemma fullBrauerAlgEquivDualNumberOfCardOne_fullVertexIdem
    (hcard : Nat.card Γ.Polygon = 1) (hall : ∀ h : H, Γ.specialCycleLength h = 1)
    (U : Γ.Polygon) :
    Γ.fullBrauerAlgEquivDualNumberOfCardOne k hcard hall (Γ.fullVertexIdem k U) = 1 :=
  let _ : Subsingleton Γ.Polygon := (Nat.card_eq_one_iff_unique.mp hcard).1
  Γ.fullBrauerAlgEquivDualNumber_fullVertexIdem k hall U

/-- `BrauerConfiguration.fullBrauerAlgEquivDualNumberOfCardOne` maps every arrow coset
$\widetilde{\alpha}_h$ to `DualNumber.eps`. -/
@[simp, grind =] lemma fullBrauerAlgEquivDualNumberOfCardOne_fullArrowElem
    (hcard : Nat.card Γ.Polygon = 1) (hall : ∀ h : H, Γ.specialCycleLength h = 1) (h : H) :
    Γ.fullBrauerAlgEquivDualNumberOfCardOne k hcard hall (Γ.fullArrowElem k h) =
      DualNumber.eps :=
  let _ : Subsingleton Γ.Polygon := (Nat.card_eq_one_iff_unique.mp hcard).1
  Γ.fullBrauerAlgEquivDualNumber_fullArrowElem k hall h

/-- Under `BrauerConfiguration.fullBrauerAlgEquivDualNumberOfCardOne`, the inverse image of
`DualNumber.eps` equals $\overline{\widetilde{\alpha}}_h$ for every angle $h \in H$. -/
lemma fullBrauerAlgEquivDualNumberOfCardOne_symm_eps
    (hcard : Nat.card Γ.Polygon = 1) (hall : ∀ h : H, Γ.specialCycleLength h = 1) (h : H) :
    (Γ.fullBrauerAlgEquivDualNumberOfCardOne k hcard hall).symm DualNumber.eps =
      Γ.fullArrowElem k h :=
  let _ : Subsingleton Γ.Polygon := (Nat.card_eq_one_iff_unique.mp hcard).1
  Γ.fullBrauerAlgEquivDualNumber_symm_eps k hall h

end DegenerateDualNumberCollapse

section Witnesses

/-- Concrete non-vacuity evaluation on `loopBrauerGraph`: over any nontrivial commutative ring $k$,
the unpruned single-loop Brauer graph algebra $\widetilde{\Lambda}_\Gamma(k)$ has free $k$-rank
$4$. -/
theorem finrank_fullBrauerAlgebra_loopBrauerGraph (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (loopBrauerGraph.FullBrauerAlgebra k) = 4 := by
  rw [(loopBrauerGraph.fullBrauerAlgEquiv k).toLinearEquiv.finrank_eq,
    finrank_brauerAlgebra_loopBrauerGraph k]

/-- `allTruncatedEdgeBrauerConfig` has a unique polygon (`Subsingleton Polygon`). -/
instance instSubsingletonPolygonAllTruncatedEdgeBrauerConfig :
    Subsingleton allTruncatedEdgeBrauerConfig.Polygon :=
  ⟨by
    rintro U V
    obtain ⟨h₁, rfl⟩ := allTruncatedEdgeBrauerConfig.exists_polygonOf_eq U
    obtain ⟨h₂, rfl⟩ := allTruncatedEdgeBrauerConfig.exists_polygonOf_eq V
    exact (allTruncatedEdgeBrauerConfig.polygonOf_eq_iff).mpr trivial⟩

/-- Every angle in `allTruncatedEdgeBrauerConfig` has special-cycle length $1$. -/
lemma specialCycleLength_allTruncatedEdgeBrauerConfig (h : Fin 2) :
    allTruncatedEdgeBrauerConfig.specialCycleLength h = 1 := by
  rw [allTruncatedEdgeBrauerConfig.specialCycleLength_apply,
    ← allTruncatedEdgeBrauerConfig.isTruncated_iff]
  exact isTruncated_allTruncatedEdgeBrauerConfig (allTruncatedEdgeBrauerConfig.s h)

/-- Concrete non-vacuity specialization of `BrauerConfiguration.fullBrauerAlgEquivDualNumber` to the
degenerate single-edge all-truncated configuration `allTruncatedEdgeBrauerConfig` on `Fin 2`. -/
noncomputable def allTruncatedEdgeFullBrauerAlgEquivDualNumber (k : Type*) [CommRing k] :
    allTruncatedEdgeBrauerConfig.FullBrauerAlgebra k ≃ₐ[k] DualNumber k :=
  allTruncatedEdgeBrauerConfig.fullBrauerAlgEquivDualNumber k
    specialCycleLength_allTruncatedEdgeBrauerConfig

/-- Definitional unfolding of
`BrauerConfiguration.allTruncatedEdgeFullBrauerAlgEquivDualNumber`. -/
lemma allTruncatedEdgeFullBrauerAlgEquivDualNumber_def (k : Type*) [CommRing k] :
    allTruncatedEdgeFullBrauerAlgEquivDualNumber k =
      allTruncatedEdgeBrauerConfig.fullBrauerAlgEquivDualNumber k
        specialCycleLength_allTruncatedEdgeBrauerConfig := rfl

/-- `BrauerConfiguration.allTruncatedEdgeFullBrauerAlgEquivDualNumber` maps the unique vertex
idempotent to $1$. -/
@[simp, grind =] lemma allTruncatedEdgeFullBrauerAlgEquivDualNumber_fullVertexIdem
    (k : Type*) [CommRing k] (U : allTruncatedEdgeBrauerConfig.Polygon) :
    allTruncatedEdgeFullBrauerAlgEquivDualNumber k
        (allTruncatedEdgeBrauerConfig.fullVertexIdem k U) = 1 :=
  allTruncatedEdgeBrauerConfig.fullBrauerAlgEquivDualNumber_fullVertexIdem k
    specialCycleLength_allTruncatedEdgeBrauerConfig U

/-- `BrauerConfiguration.allTruncatedEdgeFullBrauerAlgEquivDualNumber` maps every arrow coset to
`DualNumber.eps`. -/
@[simp, grind =] lemma allTruncatedEdgeFullBrauerAlgEquivDualNumber_fullArrowElem
    (k : Type*) [CommRing k] (h : Fin 2) :
    allTruncatedEdgeFullBrauerAlgEquivDualNumber k
        (allTruncatedEdgeBrauerConfig.fullArrowElem k h) = DualNumber.eps :=
  allTruncatedEdgeBrauerConfig.fullBrauerAlgEquivDualNumber_fullArrowElem k
    specialCycleLength_allTruncatedEdgeBrauerConfig h

/-- Under `BrauerConfiguration.allTruncatedEdgeFullBrauerAlgEquivDualNumber`, the inverse image of
`DualNumber.eps` equals $\overline{\widetilde{\alpha}}_h$ for every angle $h$. -/
lemma allTruncatedEdgeFullBrauerAlgEquivDualNumber_symm_eps
    (k : Type*) [CommRing k] (h : Fin 2) :
    (allTruncatedEdgeFullBrauerAlgEquivDualNumber k).symm DualNumber.eps =
      allTruncatedEdgeBrauerConfig.fullArrowElem k h :=
  allTruncatedEdgeBrauerConfig.fullBrauerAlgEquivDualNumber_symm_eps k
    specialCycleLength_allTruncatedEdgeBrauerConfig h

end Witnesses

end BrauerConfiguration
