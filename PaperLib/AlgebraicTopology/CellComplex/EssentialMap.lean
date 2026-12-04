module

public import PaperLib.AlgebraicTopology.Cellular.Cochain
public import PaperLib.RepresentationTheory.Homological.RelativeProjectivity.CohomologicalDimension
public import TauCeti.Algebra.Homology.HomologicalComplex.Augmented
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentedGroupResolution
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Topology.Covering.Pullback
public import TauCeti.Topology.CWComplex.Classical.CellularApproximation

import Mathlib.Algebra.Category.ModuleCat.Images
import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible

/-!
# Projective Boundary Truncation, Cohomological Dimension Bounds, and Essential Maps

This module develops chain-homotopy truncation along projective boundary subobjects and its
homological and geometric consequences for discrete cohomological dimension, aspherical cell
decompositions, few-relator groups, essential maps into classifying spaces, and Morse critical
point counts on closed manifolds.

## Main declarations

* `ChainComplex.exists_homotopy_zero_gt_of_projective_image`,
  `ChainComplex.homologyMap_linearYonedaFunctor_eq_zero_of_projective_image`: if $f : C \to D$ is
  a chain map in an abelian category with $C_i$ projective and $D$ exact in degrees $\ge k$
  ($k \ge 1$) and the boundary object $\mathrm{im}(\partial_k^C)$ is projective, then $f$ is chain
  homotopic to a chain map vanishing above degree $k$ and therefore induces zero on
  $H^d(\mathrm{Hom}(-, V))$ for all $d > k$.
* `Rep.hasCohomologicalDimensionLE_of_projective_image`,
  `Rep.cohomologicalDimension_le_of_projective_image`: a projective resolution $P_* \to k$ of the
  trivial $G$-representation with $\mathrm{im}(\partial_k^P)$ projective ($k \ge 1$) bounds
  $\mathrm{cd}_k(G) \le k$.
* `Rep.HasBoundedSubmoduleProjectivity`, `Rep.hasBoundedSubmoduleProjectivity_def`,
  `Rep.hasBoundedSubmoduleProjectivity_iff`, `Rep.hasBoundedSubmoduleProjectivity_of_field_iff`,
  `Rep.exists_nontrivial_hasBoundedSubmoduleProjectivity`,
  `Rep.exists_nontrivial_not_hasBoundedSubmoduleProjectivity`: bounded-generator projectivity
  predicate under the $R$-torsion-free quotient condition $(\star)$, field specialization, and
  separating `[Nontrivial]` positive and negative witnesses.
* `Rep.noZeroSMulDivisors_cokernel_resolution_d`, `Rep.noZeroSMulDivisors_free_V`,
  `Rep.cohomologicalDimension_le_of_resolution_free_card_le`,
  `Rep.lt_card_resolution_basis_of_lt_cohomologicalDimension`,
  `TauCeti.cellularChainComplexRepXIsoFree`,
  `TauCeti.cohomologicalDimension_le_of_isAspherical_card_cell_le`,
  `TauCeti.lt_card_cell_of_isAspherical_of_lt_cohomologicalDimension`,
  `TauCeti.lt_natCard_cell_of_isAspherical_of_lt_cohomologicalDimension`,
  `TauCeti.cohomologicalDimension_presentedGroup_le_two`: cohomological dimension upper bounds,
  aspherical CW cell-count lower bounds in degrees $0 < k < \mathrm{cd}_R(G)$, and the $\le 2$
  cohomological dimension bound for $n$-relator presented groups.
* `TauCeti.pullbackMulAction`, `TauCeti.isQuotientCoveringMap_pullback_fst`,
  `TauCeti.baseMapOfUnivHom`, `TauCeti.isCellular_pullback_snd`,
  `TauCeti.pullbackCellularChainMapRep`, `TauCeti.IsDEssentialCellularMap`,
  `TauCeti.isDEssentialCellularMap_def`, `TauCeti.isDEssentialCellularMap_iff`,
  `TauCeti.lt_card_cell_of_isDEssentialCellularMap`,
  `TauCeti.cellularCochainComplexIsoLinearYonedaTrivial`,
  `TauCeti.cellularCochainComplexMap_comp_isoLinearYonedaTrivial`,
  `TauCeti.lt_card_cell_of_singularCohomologyMap_ne_zero`,
  `TauCeti.lt_card_cell_of_singularHomologyMap_ne_zero`,
  `TauCeti.lt_card_cell_of_classifyingSpace_singularHomologyMap_ne_zero`,
  `TauCeti.IsMorse.lt_criticalCount_of_singularHomologyMap_ne_zero`: equivariant pullback cellular
  chain maps, $d$-essential maps with local coefficients, cell-count lower bounds in degrees
  $0 < k < d$, Kronecker duality from nonzero homology pushforward over a field, and Morse critical
  point lower bounds on compact boundaryless manifolds.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Limits Opposite Set Topology
  Topology.RelCWComplex
open scoped ContinuousMap Manifold ContDiff MonoidAlgebra

/-! ### Part 1: Chain-Homotopy Truncation Along Projective Boundaries -/

namespace ChainComplex

section Truncation

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]

/-- Construct the truncated chain map $f' : C \longrightarrow D$ agreeing with $f$ below degree $k$,
vanishing above degree $k$, and factoring through a chosen lift $\lambda : \mathrm{im}(\partial_k^C)
\longrightarrow D_k$ in degree $k$. -/
private def truncatedHom {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D) {k : ℕ} (hk : 1 ≤ k)
    (lam : Limits.image (C.d k (k - 1)) ⟶ D.X k)
    (hlam : lam ≫ D.d k (k - 1) = Limits.image.ι (C.d k (k - 1)) ≫ f.f (k - 1)) : C ⟶ D where
  f i :=
    if i < k then f.f i
    else if h : i = k then
      eqToHom (congrArg C.X h) ≫ Limits.factorThruImage (C.d k (k - 1)) ≫
        lam ≫ eqToHom (congrArg D.X h.symm)
    else 0
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst i
    by_cases hjk : j + 1 < k
    · have hj : j < k := by omega
      simp only [hjk, ↓reduceIte, hj]
      exact f.comm (j + 1) j
    · by_cases hjeq : j + 1 = k
      · rcases k with _ | m
        · omega
        · have hjm : j = m := by omega
          subst hjm
          have hjlt : j < j + 1 := Nat.lt_succ_self j
          simp only [lt_self_iff_false, ↓reduceIte, ↓reduceDIte, hjlt, eqToHom_refl,
            Category.id_comp, Category.assoc]
          exact (congrArg (Limits.factorThruImage (C.d (j + 1) j) ≫ ·) hlam).trans
            (Limits.image.fac_assoc (C.d (j + 1) j) (f.f j))
      · by_cases hj : j = k
        · subst hj
          have h1 : ¬ (j + 1 < j) := by omega
          have h2 : j + 1 ≠ j := by omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte, zero_comp, lt_self_iff_false, eqToHom_refl,
            Category.id_comp, Category.comp_id]
          have hzero : C.d (j + 1) j ≫ Limits.factorThruImage (C.d j (j - 1)) = 0 := by
            rw [← cancel_mono (Limits.image.ι (C.d j (j - 1))), Category.assoc, Limits.image.fac,
              C.d_comp_d, zero_comp]
          rw [← Category.assoc, hzero, zero_comp]
        · have h1 : ¬ (j + 1 < k) := hjk
          have h2 : j + 1 ≠ k := hjeq
          have h3 : ¬ (j < k) := by omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte, h3, hj, zero_comp, comp_zero]

/-- Auxiliary state `(s_n, prevTerm_n)` constructed by `Nat.rec` for the chain-homotopy
contraction of `g = f - f'`. -/
private def truncationStep {C D : ChainComplex 𝒜 ℕ} (g : C ⟶ D) {k : ℕ} (hk : 1 ≤ k)
    (hproj : ∀ i, k ≤ i → Projective (C.X i))
    (hexact : ∀ i, k ≤ i → (D.sc i).Exact)
    (hg_lt : ∀ i < k, g.f i = 0)
    (hgk : g.f k ≫ D.d k (k - 1) = 0) :
    (n : ℕ) → Σ' (prevTerm : C.X n ⟶ D.X n) (s : C.X n ⟶ D.X (n + 1)),
      (n < k → s = 0) ∧ (C.d (n + 1) n ≫ prevTerm = 0) ∧
      (prevTerm + s ≫ D.d (n + 1) n = g.f n) :=
  Nat.rec
    ⟨0, 0, fun _ ↦ rfl, comp_zero, by simp [hg_lt 0 (by omega)]⟩
    fun n prev ↦
      let prevTerm : C.X (n + 1) ⟶ D.X (n + 1) := C.d (n + 1) n ≫ prev.2.1
      have hdd : C.d (n + 2) (n + 1) ≫ prevTerm = 0 := by
        dsimp only [prevTerm]
        rw [← Category.assoc, C.d_comp_d, zero_comp]
      ⟨prevTerm,
        if hlt : n + 1 < k then
          ⟨0, fun _ ↦ rfl, hdd, by
            simp [prevTerm, prev.2.2.1 (by omega), hg_lt (n + 1) hlt]⟩
        else
          let hkn : k ≤ n + 1 := Nat.le_of_not_lt hlt
          let _ : Projective (C.X (n + 1)) := hproj (n + 1) hkn
          let hex : (ShortComplex.mk (D.d (n + 2) (n + 1)) (D.d (n + 1) n)
              (D.d_comp_d (n + 2) (n + 1) n)).Exact :=
            (D.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).mp
              ((D.exactAt_iff (n + 1)).mpr (hexact (n + 1) hkn))
          let target : C.X (n + 1) ⟶ D.X (n + 1) := g.f (n + 1) - prevTerm
          have hcycle : target ≫ D.d (n + 1) n = 0 := by
            by_cases hkeq : n + 1 = k
            · dsimp only [target, prevTerm]
              rw [prev.2.2.1 (by omega), comp_zero, sub_zero]
              have hksub : k - 1 = n := by omega
              cases hkeq
              cases hksub
              exact hgk
            · have hprev_eq : prev.2.1 ≫ D.d (n + 1) n = g.f n - prev.1 :=
                eq_sub_of_add_eq' prev.2.2.2.2
              dsimp only [target, prevTerm]
              rw [Preadditive.sub_comp, Category.assoc, hprev_eq, Preadditive.comp_sub,
                g.comm (n + 1) n, prev.2.2.2.1, sub_zero, sub_self]
          let sn : C.X (n + 1) ⟶ D.X (n + 2) := hex.liftFromProjective target hcycle
          ⟨sn, fun h ↦ (hlt h).elim, hdd, by
            rw [hex.liftFromProjective_comp target hcycle]
            dsimp only [target]
            abel⟩⟩

/-- **Chain-homotopy truncation along a projective boundary.** Let $f : C \longrightarrow D$ be a
chain map in an abelian category, and let $k \ge 1$. Suppose $C_i$ is projective for every
$i \ge k$, $D$ is exact in every degree $i \ge k$, and the boundary object
$\mathrm{im}(\partial_k^C)$ is projective. Then $f$ is chain homotopic to a chain map
$f' : C \longrightarrow D$ agreeing with $f$ in degrees $< k$ and vanishing in degrees $> k$. -/
theorem exists_homotopy_zero_gt_of_projective_image {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D)
    {k : ℕ} (hk : 1 ≤ k) (hproj : ∀ i, k ≤ i → Projective (C.X i))
    (hexact : ∀ i, k ≤ i → (D.sc i).Exact)
    [Projective (Limits.image (C.d k (k - 1)))] :
    ∃ f' : C ⟶ D, Nonempty (Homotopy f f') ∧
      (∀ i < k, f'.f i = f.f i) ∧ (∀ i > k, f'.f i = 0) := by
  let F : MonoFactorisation (C.d k (k - 1) ≫ f.f (k - 1)) :=
    { I := Limits.image (D.d k (k - 1)), m := Limits.image.ι (D.d k (k - 1))
      e := f.f k ≫ Limits.factorThruImage (D.d k (k - 1))
      fac := by rw [Category.assoc, Limits.image.fac, f.comm k (k - 1)] }
  have he_zero : kernel.ι (C.d k (k - 1)) ≫ F.e = 0 := by
    rw [← cancel_mono F.m, Category.assoc, F.fac, zero_comp, ← Category.assoc, kernel.condition,
      zero_comp]
  let uCoim : Abelian.coimage (C.d k (k - 1)) ⟶ Limits.image (D.d k (k - 1)) :=
    cokernel.desc (kernel.ι (C.d k (k - 1))) F.e he_zero
  have hker_fac : kernel.ι (C.d k (k - 1)) ≫ Limits.factorThruImage (C.d k (k - 1)) = 0 := by
    rw [← cancel_mono (Limits.image.ι (C.d k (k - 1))), Category.assoc, Limits.image.fac,
      kernel.condition, zero_comp]
  let coimToLim : Abelian.coimage (C.d k (k - 1)) ⟶ Limits.image (C.d k (k - 1)) :=
    cokernel.desc (kernel.ι (C.d k (k - 1))) (Limits.factorThruImage (C.d k (k - 1))) hker_fac
  have _ : Epi coimToLim := epi_of_epi_fac (cokernel.π_desc _ _ _)
  have _ : Mono coimToLim := by
    have hfac : coimToLim ≫ Limits.image.ι (C.d k (k - 1)) =
        Abelian.factorThruCoimage (C.d k (k - 1)) := by
      rw [← cancel_epi (cokernel.π (kernel.ι (C.d k (k - 1)))), cokernel.π_desc_assoc,
        Limits.image.fac, Abelian.coimage.fac]
    let _ := Abelian.nonPreadditiveAbelian (C := 𝒜)
    exact mono_of_mono_fac hfac
  have _ : IsIso coimToLim := isIso_of_mono_of_epi coimToLim
  let u : Limits.image (C.d k (k - 1)) ⟶ Limits.image (D.d k (k - 1)) := inv coimToLim ≫ uCoim
  have hu : u ≫ Limits.image.ι (D.d k (k - 1)) =
      Limits.image.ι (C.d k (k - 1)) ≫ f.f (k - 1) := by
    rw [← cancel_epi (Limits.factorThruImage (C.d k (k - 1)))]
    have hfac_coim : cokernel.π (kernel.ι (C.d k (k - 1))) ≫ coimToLim =
        Limits.factorThruImage (C.d k (k - 1)) := cokernel.π_desc _ _ _
    rw [← hfac_coim, Category.assoc]
    change cokernel.π (kernel.ι (C.d k (k - 1))) ≫
        (coimToLim ≫ (inv coimToLim ≫ uCoim) ≫ Limits.image.ι (D.d k (k - 1))) =
      (cokernel.π (kernel.ι (C.d k (k - 1))) ≫ coimToLim) ≫
        Limits.image.ι (C.d k (k - 1)) ≫ f.f (k - 1)
    rw [Category.assoc (inv coimToLim), IsIso.hom_inv_id_assoc, cokernel.π_desc_assoc,
      hfac_coim, Limits.image.fac_assoc]
    exact F.fac
  let lam : Limits.image (C.d k (k - 1)) ⟶ D.X k :=
    Projective.factorThru u (Limits.factorThruImage (D.d k (k - 1)))
  have hlam : lam ≫ D.d k (k - 1) = Limits.image.ι (C.d k (k - 1)) ≫ f.f (k - 1) := by
    rw [← Limits.image.fac (D.d k (k - 1)), ← Category.assoc, Projective.factorThru_comp, hu]
  let f' : C ⟶ D := truncatedHom f hk lam hlam
  have hf'_lt : ∀ i < k, f'.f i = f.f i := fun i hi ↦ by simp [f', truncatedHom, hi]
  have hf'_gt : ∀ i > k, f'.f i = 0 := fun i hi ↦ by
    have h1 : ¬ (i < k) := by omega
    have h2 : i ≠ k := by omega
    simp [f', truncatedHom, h1, h2]
  let g : C ⟶ D := f - f'
  have hg_lt : ∀ i < k, g.f i = 0 := fun i hi ↦ by simp [g, hf'_lt i hi]
  have hgk : g.f k ≫ D.d k (k - 1) = 0 := by
    have hfk' : f'.f k = Limits.factorThruImage (C.d k (k - 1)) ≫ lam := by simp [f', truncatedHom]
    simp only [g, HomologicalComplex.sub_f_apply, Preadditive.sub_comp, hfk', Category.assoc, hlam,
      Limits.image.fac_assoc, f.comm k (k - 1), sub_self]
  let seq := truncationStep g hk hproj hexact hg_lt hgk
  let hhom : ∀ i j, C.X i ⟶ D.X j := fun i j ↦
    if hij : i + 1 = j then (seq i).2.1 ≫ eqToHom (by rw [hij]) else 0
  have hcomm (i : ℕ) : g.f i = dNext i hhom + prevD i hhom := by
    have hseq := (seq i).2.2.2.2
    rcases i with _ | m
    · rw [dNext_eq_zero hhom 0 (by simp), zero_add,
        prevD_eq hhom (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
      simp only [hhom, ↓reduceDIte, eqToHom_refl, Category.comp_id]
      exact (zero_add ((seq 0).2.1 ≫ D.d 1 0)).symm.trans hseq |>.symm
    · rw [dNext_eq hhom (show (ComplexShape.down ℕ).Rel (m + 1) m by simp),
        prevD_eq hhom (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) by simp)]
      simp only [hhom, ↓reduceDIte, eqToHom_refl, Category.comp_id]
      exact hseq.symm
  let hnull : Homotopy g 0 :=
    { hom := hhom
      zero i j hij := by
        simp only [ComplexShape.down_Rel] at hij
        have hne : ¬ (i + 1 = j) := by omega
        simp [hhom, hne]
      comm i := by simp [hcomm i] }
  exact ⟨f', ⟨Homotopy.equivSubZero.symm hnull⟩, hf'_lt, hf'_gt⟩

/-- **Cohomological vanishing above a projective boundary.** Under the hypotheses of
`ChainComplex.exists_homotopy_zero_gt_of_projective_image`, for every $R$-linear structure on
$\mathcal{A}$, every coefficient object $V \in \mathcal{A}$, and every degree $d > k$, the induced
map on cohomology $H^d(\mathrm{Hom}(D, V)) \longrightarrow H^d(\mathrm{Hom}(C, V))$ is zero. -/
theorem homologyMap_linearYonedaFunctor_eq_zero_of_projective_image
    (R : Type*) [Ring R] [Linear R 𝒜] {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D)
    {k : ℕ} (hk : 1 ≤ k) (hproj : ∀ i, k ≤ i → Projective (C.X i))
    (hexact : ∀ i, k ≤ i → (D.sc i).Exact)
    [Projective (Limits.image (C.d k (k - 1)))] (V : 𝒜) {d : ℕ} (hd : k < d) :
    HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor R V).map f.op) d = 0 := by
  obtain ⟨f', ⟨H⟩, -, hf'_gt⟩ := exists_homotopy_zero_gt_of_projective_image f hk hproj hexact
  rw [(H.linearYonedaFunctorMap R V).homologyMap_eq d]
  apply (cancel_epi (((TauCeti.ChainComplex.linearYonedaFunctor R V).obj (op D)).homologyπ d)).1
  rw [HomologicalComplex.homologyπ_naturality, comp_zero]
  have hcycles0 :
      HomologicalComplex.cyclesMap (K := D.linearYonedaObj R V) (L := C.linearYonedaObj R V)
        ((TauCeti.ChainComplex.linearYonedaFunctor R V).map f'.op) d = 0 := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun a ↦ ?_
    apply (ModuleCat.mono_iff_injective ((C.linearYonedaObj R V).iCycles d)).mp inferInstance
    have h1 := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply
      (k := R) (Y := V) (X := D) f' d a
    rw [hf'_gt d hd] at h1
    exact h1.trans
      ((Limits.zero_comp (f := ((D.linearYonedaObj R V).iCycles d a : D.X d ⟶ V))).trans
        (by simp; rfl))
  exact (congrArg
    (CategoryStruct.comp ·
      (((TauCeti.ChainComplex.linearYonedaFunctor R V).obj (op C)).homologyπ d))
    hcycles0).trans zero_comp

end Truncation

end ChainComplex

/-! ### Part 2: `Rep` Resolution Truncation and Condition $(\star)$ -/

namespace Rep

universe u

/-- **Cohomological dimension upper bound from a projective resolution boundary.** If $P_* \to R$
is a projective resolution of the trivial $G$-representation over a commutative ring $R$, $k \ge 1$,
and the boundary object $\mathrm{im}(\partial_k^P)$ is projective in `Rep R G`, then
`Rep.HasCohomologicalDimensionLE R G k` holds. -/
theorem hasCohomologicalDimensionLE_of_projective_image {R G : Type u} [CommRing R] [Group G]
    (P : ProjectiveResolution (Rep.trivial R G R)) {k : ℕ} (hk : 1 ≤ k)
    [Projective (Limits.image (P.complex.d k (k - 1)))] :
    HasCohomologicalDimensionLE R G k := by
  rw [hasCohomologicalDimensionLE_iff_isZero_succ]
  intro A
  have hexact : ∀ i, k ≤ i → (P.complex.sc i).Exact := fun i hi ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [← P.complex.exactAt_iff (m + 1),
      P.complex.exactAt_iff' (m + 2) (m + 1) m (by simp) (by simp)]
    exact P.exact_succ m
  have hzero := ChainComplex.homologyMap_linearYonedaFunctor_eq_zero_of_projective_image R
    (𝟙 P.complex) hk (fun i _ ↦ inferInstance) hexact A (Nat.lt_succ_self k)
  rw [op_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hzero
  exact ((Limits.IsZero.iff_id_eq_zero _).mpr hzero).of_iso (groupCohomologyIso A (k + 1) P)

/-- **Cohomological dimension inequality from a projective resolution boundary.** Under the
hypotheses of `Rep.hasCohomologicalDimensionLE_of_projective_image`, one has
$\mathrm{cd}_R(G) \le k$. -/
theorem cohomologicalDimension_le_of_projective_image {R G : Type u} [CommRing R] [Group G]
    (P : ProjectiveResolution (Rep.trivial R G R)) {k : ℕ} (hk : 1 ≤ k)
    [Projective (Limits.image (P.complex.d k (k - 1)))] :
    cohomologicalDimension R G ≤ (k : ℕ∞) :=
  (cohomologicalDimension_le_nat_iff k).mpr (hasCohomologicalDimensionLE_of_projective_image P hk)

/-- **Bounded-generator submodule projectivity under condition $(\star)$.** Over a commutative ring
$R$ and group $G$, `Rep.HasBoundedSubmoduleProjectivity R G n` asserts that for every free
representation morphism $\alpha : R[G]^{(\kappa)} \longrightarrow R[G]^{(\iota)}$ generated by a set
$\kappa$ of extended cardinality at most $n$ whose cokernel is $R$-torsion-free
(`NoZeroSMulDivisors R (cokernel α).V`), the image $\mathrm{im}(\alpha)$ is projective in
`Rep R G`. Over a field $R = K$, the $K$-torsion-freeness condition is automatic. -/
def HasBoundedSubmoduleProjectivity (R G : Type u) [CommRing R] [Group G] (n : ℕ) : Prop :=
  ∀ (ι κ : Type u), ENat.card κ ≤ (n : ℕ∞) →
    ∀ (α : Rep.free R G κ ⟶ Rep.free R G ι),
      NoZeroSMulDivisors R (cokernel α).V → Projective (Limits.image α)

/-- Definitional unfolding of `Rep.HasBoundedSubmoduleProjectivity`. -/
theorem hasBoundedSubmoduleProjectivity_def (R G : Type u) [CommRing R] [Group G] (n : ℕ) :
    HasBoundedSubmoduleProjectivity R G n =
      (∀ (ι κ : Type u), ENat.card κ ≤ (n : ℕ∞) →
        ∀ (α : Rep.free R G κ ⟶ Rep.free R G ι),
          NoZeroSMulDivisors R (cokernel α).V → Projective (Limits.image α)) :=
  (rfl)

/-- Equivalence unfolding `Rep.HasBoundedSubmoduleProjectivity`. -/
@[simp, grind =]
theorem hasBoundedSubmoduleProjectivity_iff {R G : Type u} [CommRing R] [Group G] {n : ℕ} :
    HasBoundedSubmoduleProjectivity R G n ↔
      ∀ (ι κ : Type u), ENat.card κ ≤ (n : ℕ∞) →
        ∀ (α : Rep.free R G κ ⟶ Rep.free R G ι),
          NoZeroSMulDivisors R (cokernel α).V → Projective (Limits.image α) :=
  Iff.rfl

/-- Over a field $K$, `Rep.HasBoundedSubmoduleProjectivity K G n` drops the automatic
$K$-torsion-freeness guard on the cokernel. -/
theorem hasBoundedSubmoduleProjectivity_of_field_iff {K G : Type u} [Field K] [Group G] {n : ℕ} :
    HasBoundedSubmoduleProjectivity K G n ↔
      ∀ (ι κ : Type u), ENat.card κ ≤ (n : ℕ∞) →
        ∀ (α : Rep.free K G κ ⟶ Rep.free K G ι), Projective (Limits.image α) :=
  ⟨fun h ι κ hκ α ↦ h ι κ hκ α inferInstance, fun h ι κ hκ α _ ↦ h ι κ hκ α⟩

/-! ### Part 3: Cohomological Dimension Bounds and Aspherical Cell Counts -/

/-- **Torsion-freeness of resolution boundary cokernels.** Let $P_* \to R$ be a projective
resolution of the trivial $G$-representation over a commutative ring $R$ with no nonzero $R$-scalar
zero-divisors on itself (`NoZeroSMulDivisors R R`), and assume each underlying $R$-module $P_m$ is
$R$-torsion-free. Then for every $k \ge 1$, the cokernel of $\partial_k^P : P_k \longrightarrow
P_{k-1}$ is $R$-torsion-free. -/
theorem noZeroSMulDivisors_cokernel_resolution_d {R G : Type u} [CommRing R] [Group G]
    [NoZeroSMulDivisors R R] (P : ProjectiveResolution (Rep.trivial R G R))
    (hX : ∀ m, NoZeroSMulDivisors R (P.complex.X m).V) {k : ℕ} (hk : 1 ≤ k) :
    NoZeroSMulDivisors R (cokernel (P.complex.d k (k - 1))).V := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · let S0 := ShortComplex.mk (P.complex.d 1 0) (P.π.f 0) (P.complex_d_comp_π_f_zero)
    have : Mono (cokernel.desc S0.f S0.g S0.zero) := P.exact₀.mono_cokernelDesc
    let desc0' := cokernel.desc S0.f S0.g S0.zero ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (Rep.trivial R G R)).hom
    have : NoZeroSMulDivisors R (Rep.trivial R G R).V := (inferInstance : NoZeroSMulDivisors R R)
    exact ((Rep.mono_iff_injective desc0').mp inferInstance).noZeroSMulDivisors
      desc0'.hom.toLinearMap (map_zero _) (map_smul _)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    let Sm := ShortComplex.mk (P.complex.d (m + 2) (m + 1)) (P.complex.d (m + 1) m)
      (P.complex.d_comp_d (m + 2) (m + 1) m)
    let descm := cokernel.desc Sm.f Sm.g Sm.zero
    have : Mono descm := (P.exact_succ m).mono_cokernelDesc
    have : NoZeroSMulDivisors R (P.complex.X m).V := hX m
    exact ((Rep.mono_iff_injective descm).mp inferInstance).noZeroSMulDivisors
      descm.hom.toLinearMap (map_zero _) (map_smul _)

/-- Every free representation `Rep.free R G ι` over a torsion-free commutative ring $R$ has no
nonzero $R$-scalar zero-divisors on its underlying module. -/
theorem noZeroSMulDivisors_free_V (R G ι : Type u) [CommRing R] [Monoid G]
    [NoZeroSMulDivisors R R] :
    NoZeroSMulDivisors R (Rep.free R G ι).V := by
  refine ⟨fun {r x} hrx ↦ ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    ext i : 1
    refine MonoidAlgebra.ext_iff.mpr (Finsupp.ext fun g ↦ ?_)
    have h1 : (r • x) i = 0 := by rw [hrx]; rfl
    have h2 : r • (x i).coeff g = 0 := by
      simpa [Finsupp.smul_apply] using congrArg (fun z : R[G] ↦ z.coeff g) h1
    simpa using (eq_zero_or_eq_zero_of_smul_eq_zero h2).resolve_left hr

/-- **Cohomological dimension bound from a bounded-rank free resolution step.** Suppose $R$ has no
nonzero $R$-scalar zero-divisors on itself, `Rep.HasBoundedSubmoduleProjectivity R G n` holds, and
$P_* \to R$ is a resolution of the trivial $G$-representation by free representations
$P_m \cong R[G]^{(\iota_m)}$. If $\mathrm{card}(\iota_k) \le n$ for some $k \ge 1$, then
$\mathrm{cd}_R(G) \le k$. -/
theorem cohomologicalDimension_le_of_resolution_free_card_le {R G : Type u} [CommRing R] [Group G]
    [NoZeroSMulDivisors R R] {n : ℕ} (hprop : HasBoundedSubmoduleProjectivity R G n)
    (P : ProjectiveResolution (Rep.trivial R G R))
    {ι : ℕ → Type u} (e : ∀ m, P.complex.X m ≅ Rep.free R G (ι m))
    {k : ℕ} (hk : 1 ≤ k) (hcard : ENat.card (ι k) ≤ (n : ℕ∞)) :
    cohomologicalDimension R G ≤ (k : ℕ∞) := by
  have hX : ∀ m, NoZeroSMulDivisors R (P.complex.X m).V := fun m ↦ by
    have := noZeroSMulDivisors_free_V R G (ι m)
    exact Function.Injective.noZeroSMulDivisors (e m).hom.hom.toLinearMap
      ((Rep.mono_iff_injective (e m).hom).mp inferInstance) (map_zero _) (map_smul _)
  have hcokP := noZeroSMulDivisors_cokernel_resolution_d P hX hk
  let α : Rep.free R G (ι k) ⟶ Rep.free R G (ι (k - 1)) :=
    (e k).inv ≫ P.complex.d k (k - 1) ≫ (e (k - 1)).hom
  let arrowIso : Arrow.mk (P.complex.d k (k - 1)) ≅ Arrow.mk α :=
    Arrow.isoMk (e k) (e (k - 1)) (by simp [α])
  let cokIso : cokernel α ≅ cokernel (P.complex.d k (k - 1)) :=
    Limits.cokernel.mapIso α (P.complex.d k (k - 1)) (e k).symm (e (k - 1)).symm (by simp [α])
  have hcokα : NoZeroSMulDivisors R (cokernel α).V :=
    Function.Injective.noZeroSMulDivisors cokIso.hom.hom.toLinearMap
      ((Rep.mono_iff_injective cokIso.hom).mp inferInstance) (map_zero _) (map_smul _)
  have : Projective (Limits.image α) := hprop (ι (k - 1)) (ι k) hcard α hcokα
  let imgIso : Limits.image α ≅ Limits.image (P.complex.d k (k - 1)) :=
    Limits.IsImage.isoExt (Limits.Image.isImage α)
      ((Limits.Image.isImage (P.complex.d k (k - 1))).ofArrowIso arrowIso.hom)
  have : Projective (Limits.image (P.complex.d k (k - 1))) := Projective.of_iso imgIso inferInstance
  exact cohomologicalDimension_le_of_projective_image P hk

/-- **Resolution generator lower bound below the cohomological dimension.** Contrapositively to
`Rep.cohomologicalDimension_le_of_resolution_free_card_le`, for every degree $k$ with
$0 < k < \mathrm{cd}_R(G)$, the free basis $\iota_k$ in degree $k$ strictly exceeds $n$. -/
theorem lt_card_resolution_basis_of_lt_cohomologicalDimension {R G : Type u} [CommRing R] [Group G]
    [NoZeroSMulDivisors R R] {n : ℕ} (hprop : HasBoundedSubmoduleProjectivity R G n)
    (P : ProjectiveResolution (Rep.trivial R G R))
    {ι : ℕ → Type u} (e : ∀ m, P.complex.X m ≅ Rep.free R G (ι m))
    {k : ℕ} (hk0 : 0 < k) (hkcd : (k : ℕ∞) < cohomologicalDimension R G) :
    (n : ℕ∞) < ENat.card (ι k) := by
  by_contra! hle
  exact hkcd.not_ge (cohomologicalDimension_le_of_resolution_free_card_le hprop P e hk0 hle)

end Rep

namespace TauCeti

universe w

/-- Helper isomorphism identifying each term of `TauCeti.cellularChainComplexRep` with the free
representation on the $m$-cells of $C$. -/
def cellularChainComplexRepXIsoFree {E B : Type w} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (C : Set B) {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
    [T2Space B] [CWComplex C] (R : Type w) [CommRing R] (m : ℕ) :
    (cellularChainComplexRep C hG R).X m ≅ Rep.free R G (cell C m) := by
  let := cwComplexPreimage C hG.isCoveringMap
  choose s hs using fun i ↦
    exists_cellPreimageEquiv_fst_eq C hG.isCoveringMap hG.surjective (n := m) i
  exact eqToIso (cellularChainComplexRep_X C hG R m) ≪≫ cellularChainRepIsoFree C hG R s hs

/-- **Cohomological dimension upper bound for an aspherical CW complex.** Let $B$ be an aspherical
Hausdorff CW complex with quotient universal covering $p : E \to B$ for a deck group $G$ acting on
a simply connected space $E$. If $R$ is an $R$-torsion-free commutative ring,
`Rep.HasBoundedSubmoduleProjectivity R G n` holds, and $B$ has at most $n$ cells in dimension
$k \ge 1$, then $\mathrm{cd}_R(G) \le k$. -/
theorem cohomologicalDimension_le_of_isAspherical_card_cell_le
    {E B G R : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G) [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace E] {e₀ : E} {b₀ : B}
    (he₀ : p e₀ = b₀) (hb₀ : IsAspherical B b₀) [CommRing R] [NoZeroSMulDivisors R R]
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity R G n)
    {k : ℕ} (hk : 1 ≤ k) (hcell : ENat.card (cell (univ : Set B) k) ≤ (n : ℕ∞)) :
    Rep.cohomologicalDimension R G ≤ (k : ℕ∞) :=
  Rep.cohomologicalDimension_le_of_resolution_free_card_le hprop
    (cellularResolutionOfIsAspherical hG he₀ hb₀ R)
    (fun m ↦ eqToIso (congrArg (·.X m) (cellularResolutionOfIsAspherical_complex hG he₀ hb₀ R)) ≪≫
      cellularChainComplexRepXIsoFree (univ : Set B) hG R m)
    hk hcell

/-- **Cell-count lower bound for aspherical CW complexes.** Under the hypotheses of
`TauCeti.cohomologicalDimension_le_of_isAspherical_card_cell_le`, for every intermediate degree
$0 < k < \mathrm{cd}_R(G)$, the aspherical CW complex $B$ has strictly more than $n$ cells of
dimension $k$. -/
theorem lt_card_cell_of_isAspherical_of_lt_cohomologicalDimension
    {E B G R : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G) [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace E] {e₀ : E} {b₀ : B}
    (he₀ : p e₀ = b₀) (hb₀ : IsAspherical B b₀) [CommRing R] [NoZeroSMulDivisors R R]
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity R G n)
    {k : ℕ} (hk0 : 0 < k) (hkcd : (k : ℕ∞) < Rep.cohomologicalDimension R G) :
    (n : ℕ∞) < ENat.card (cell (univ : Set B) k) := by
  by_contra! hle
  exact hkcd.not_ge
    (cohomologicalDimension_le_of_isAspherical_card_cell_le hG he₀ hb₀ hprop hk0 hle)

/-- Finite-cell `Nat.card` form of
`TauCeti.lt_card_cell_of_isAspherical_of_lt_cohomologicalDimension`. -/
theorem lt_natCard_cell_of_isAspherical_of_lt_cohomologicalDimension
    {E B G R : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G) [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace E] {e₀ : E} {b₀ : B}
    (he₀ : p e₀ = b₀) (hb₀ : IsAspherical B b₀) [CommRing R] [NoZeroSMulDivisors R R]
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity R G n)
    {k : ℕ} [_root_.Finite (cell (univ : Set B) k)] (hk0 : 0 < k)
    (hkcd : (k : ℕ∞) < Rep.cohomologicalDimension R G) :
    n < Nat.card (cell (univ : Set B) k) := by
  have h := lt_card_cell_of_isAspherical_of_lt_cohomologicalDimension hG he₀ hb₀ hprop hk0 hkcd
  rwa [ENat.card_eq_coe_natCard, Nat.cast_lt] at h

/-- **Cohomological dimension at most $2$ for few-relator presented groups.** Let $\langle S \mid
\mathcal{R}\rangle$ be a group presentation with at most $n$ relators (`ENat.card Rels ≤ n`), and
let $R$ be an $R$-torsion-free commutative ring. If
`Rep.HasBoundedSubmoduleProjectivity R (PresentedGroup Rels) n` holds, then
$\mathrm{cd}_R(\mathrm{PresentedGroup}(\mathcal{R})) \le 2$. -/
theorem cohomologicalDimension_presentedGroup_le_two {S R : Type w} (Rels : Set (FreeGroup S))
    [CommRing R] [NoZeroSMulDivisors R R] {n : ℕ}
    (hrels : ENat.card Rels ≤ (n : ℕ∞))
    (hprop : Rep.HasBoundedSubmoduleProjectivity R (PresentedGroup Rels) n) :
    Rep.cohomologicalDimension R (PresentedGroup Rels) ≤ 2 := by
  have := isEmpty_killHomotopyGroupsRelativeCWComplex_attachCells_ι 2
    (TopCat.of (PresentationComplex Rels)) (PresentationComplex.basepoint Rels) (le_refl 2)
  let eCell2 : cell (univ : Set (cellularClassifyingSpace Rels)) 2 ≃ Rels :=
    (killHomotopyGroupsCWComplexCellEquiv 2 _ _ _ 2).trans
      ((Equiv.sumEmpty _ _).trans (PresentationComplex.cellTwoEquiv Rels))
  have hcard2 : ENat.card (cell (univ : Set (cellularClassifyingSpace Rels)) 2) ≤ (n : ℕ∞) :=
    (ENat.card_congr eCell2).trans_le hrels
  exact cohomologicalDimension_le_of_isAspherical_card_cell_le
    (isQuotientCoveringMap_cellularClassifyingSpace_universalCover Rels)
    (UniversalCover.proj_basepointLift _)
    (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace Rels).isAspherical
    hprop (by norm_num : 1 ≤ 2) hcard2

/-! ### Part 4: Equivariant Pullback Cellular Chains, Essential Maps, and Morse Critical Points -/

section PullbackCover

open Pointwise

/-- Deck-transformation action of $G$ on the fibre product `Function.Pullback f p` of $f : X \to B$
and a quotient covering map $p : E \to B$, acting on the $E$-coordinate while fixing $X$. -/
@[implicit_reducible]
def pullbackMulAction {X E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    [Group G] [MulAction G E] (hp : IsQuotientCoveringMap p G) (f : X → B) :
    MulAction G (Function.Pullback f p) where
  smul g w := ⟨(w.fst, g • w.snd), w.2.trans (hp.map_smul g).symm⟩
  one_smul w := Subtype.ext (Prod.ext rfl (one_smul G w.snd))
  mul_smul g h w := Subtype.ext (Prod.ext rfl (mul_smul g h w.snd))

/-- Pulling a quotient covering map $p : E \to B$ back along any continuous map $f : X \to B$
produces a quotient covering map `Function.Pullback.fst : Function.Pullback f p → X` for the
induced action `TauCeti.pullbackMulAction hp f`. -/
theorem isQuotientCoveringMap_pullback_fst {X E B G : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B} [Group G] [MulAction G E]
    (hp : IsQuotientCoveringMap p G) {f : X → B} (hf : Continuous f) :
    let _ : MulAction G (Function.Pullback f p) := pullbackMulAction hp f
    IsQuotientCoveringMap (Function.Pullback.fst : Function.Pullback f p → X) G := by
  let _ : MulAction G (Function.Pullback f p) := pullbackMulAction hp f
  have hcov : IsCoveringMap (Function.Pullback.fst : Function.Pullback f p → X) :=
    hp.isCoveringMap.pullback_fst hf
  have hsurj : Function.Surjective (Function.Pullback.fst : Function.Pullback f p → X) := fun x ↦ by
    obtain ⟨e, he⟩ := hp.surjective (f x)
    exact ⟨⟨(x, e), he.symm⟩, rfl⟩
  have hcsE : ContinuousConstSMul G E := hp.toContinuousConstSMul
  refine
    { toIsQuotientMap := (hcov.isOpenQuotientMap hsurj).isQuotientMap
      continuous_const_smul g :=
        (Function.Pullback.continuous_fst.prodMk
          ((continuous_const_smul g).comp Function.Pullback.continuous_snd)).subtype_mk _
      apply_eq_iff_mem_orbit := fun {w₁ w₂} ↦ by
        constructor
        · intro hxeq
          have hpeq : p w₁.snd = p w₂.snd := w₁.2.symm.trans ((congrArg f hxeq).trans w₂.2)
          obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hpeq
          exact ⟨g, Subtype.ext (Prod.ext hxeq.symm hg)⟩
        · rintro ⟨g, rfl⟩
          rfl
      disjoint w := by
        obtain ⟨U, hU, hdisj⟩ := hp.disjoint w.snd
        refine ⟨Function.Pullback.snd ⁻¹' U, Function.Pullback.continuous_snd.continuousAt hU,
          fun g hmeet ↦ hdisj g ?_⟩
        obtain ⟨z, ⟨z', hz'U, hgz⟩, hzU⟩ := hmeet
        exact ⟨z.snd, Set.mem_smul_set.mpr
          ⟨z'.snd, hz'U, congrArg Function.Pullback.snd hgz⟩, hzU⟩ }

end PullbackCover

section EssentialCellular

variable {X E B G : Type w} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace E] [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]
  {p : E → B} [Group G] [MulAction G E]

/-- Underlying continuous map $X \to B$ associated to a morphism
`TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)`. -/
def baseMapOfUnivHom (g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)) : C(X, B) :=
  ((Homeomorph.Set.univ B) : C((univ : Set B), B)).comp
    (g.hom.comp ((Homeomorph.Set.univ X).symm : C(X, (univ : Set X))))

/-- The second projection of the pullback cover, restricted to `univ` preimages, is cellular
whenever the base map `g` is cellular. -/
theorem isCellular_pullback_snd {g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)}
    (hg : IsCellular (univ : Set X) (univ : Set B) g) (hp : IsQuotientCoveringMap p G) :
    let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
      pullbackMulAction hp (baseMapOfUnivHom g)
    let hpull := isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous
    let _ := cwComplexPreimage (univ : Set X) hpull.isCoveringMap
    let _ := cwComplexPreimage (univ : Set B) hp.isCoveringMap
    have _ := hpull.isCoveringMap.t2Space
    have _ := hp.isCoveringMap.t2Space
    IsCellular ((Function.Pullback.fst : Function.Pullback (baseMapOfUnivHom g) p → X) ⁻¹' univ)
      (p ⁻¹' univ)
      (TopCat.ofHom ⟨fun z ↦ ⟨z.1.snd, mem_univ _⟩,
        (Function.Pullback.continuous_snd.comp continuous_subtype_val).subtype_mk _⟩) := by
  dsimp only
  let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
    pullbackMulAction hp (baseMapOfUnivHom g)
  let hpull := isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous
  let _ := cwComplexPreimage (univ : Set X) hpull.isCoveringMap
  let _ := cwComplexPreimage (univ : Set B) hp.isCoveringMap
  have _ := hpull.isCoveringMap.t2Space
  have _ := hp.isCoveringMap.t2Space
  intro m z hz
  have hpeq : p z.1.snd = (g ⟨z.1.fst, mem_univ _⟩).1 := z.1.2.symm
  have hpz : p z.1.snd ∈ skeletonLT (univ : Set B) m :=
    hpeq ▸ hg m (isCellular_restrictPreimage (univ : Set X) hpull.isCoveringMap m hz)
  change z.1.snd ∈ skeletonLT (p ⁻¹' (univ : Set B)) m
  rw [CWComplex.mem_skeletonLT_iff] at hpz ⊢
  obtain ⟨r, hrm, iB, yB, hyB, hyBeq⟩ := hpz
  have hz_mem : z.1.snd ∈ (p ⁻¹' (univ : Set B) : Set E) := mem_univ _
  obtain ⟨r', cE, yE, hyE, hyEeq⟩ := mem_iUnion₂.mp
    (CWComplex.iUnion_openCell_eq_complex (C := p ⁻¹' univ) ▸ hz_mem)
  have hpE : p z.1.snd = map (C := (univ : Set B)) r'
      (cellPreimageEquiv (univ : Set B) hp.isCoveringMap r' cE).1 yE := by
    rw [← hyEeq]
    simpa using apply_map_cellPreimageEquiv_symm (C := (univ : Set B)) hp.isCoveringMap
      (cellPreimageEquiv (univ : Set B) hp.isCoveringMap r' cE) (Metric.ball_subset_closedBall hyE)
  have hsame : (⟨r, iB⟩ : Σ k, cell (univ : Set B) k) =
      ⟨r', (cellPreimageEquiv (univ : Set B) hp.isCoveringMap r' cE).1⟩ := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_openCell_of_ne (C := (univ : Set B)) hne)
      ⟨yB, hyB, hyBeq⟩ ⟨yE, hyE, hpE.symm⟩
  have hrr' : r = r' := congrArg Sigma.fst hsame
  exact ⟨r', hrr' ▸ hrm, cE, yE, hyE, hyEeq⟩

/-- The $G$-equivariant cellular chain map from the pullback cover of $X$ to the cover of $B$
induced by a cellular map $g : X \to B$. -/
def pullbackCellularChainMapRep {g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)}
    (hg : IsCellular (univ : Set X) (univ : Set B) g) (hp : IsQuotientCoveringMap p G)
    (R : Type w) [CommRing R] :
    let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
      pullbackMulAction hp (baseMapOfUnivHom g)
    cellularChainComplexRep (univ : Set X)
        (isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous) R ⟶
      cellularChainComplexRep (univ : Set B) hp R := by
  let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
    pullbackMulAction hp (baseMapOfUnivHom g)
  let hpull := isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous
  let _ := cwComplexPreimage (univ : Set X) hpull.isCoveringMap
  let _ := cwComplexPreimage (univ : Set B) hp.isCoveringMap
  have _ := hpull.isCoveringMap.t2Space
  have _ := hp.isCoveringMap.t2Space
  let sndCell := isCellular_pullback_snd hg hp
  refine
    { f m :=
        eqToHom (cellularChainComplexRep_X (univ : Set X) hpull R m) ≫
          Rep.ofHom
            { toLinearMap := (cellularChainGroupMap _ _ sndCell (ModuleCat.of R R) m).hom
              isIntertwining' γ := by
                have h1 := cellularChainGroupMap_comp _ _
                  (isCellular_preimageSMul (univ : Set X) hpull γ) _ sndCell (ModuleCat.of R R) m
                have h2 := cellularChainGroupMap_comp _ _
                  sndCell _ (isCellular_preimageSMul (univ : Set B) hp γ) (ModuleCat.of R R) m
                have heq : cellularChainGroupMap _ _
                    (IsCellular.comp _ _ (isCellular_preimageSMul (univ : Set X) hpull γ) sndCell)
                    (ModuleCat.of R R) m =
                  cellularChainGroupMap _ _
                    (IsCellular.comp _ _ sndCell (isCellular_preimageSMul (univ : Set B) hp γ))
                    (ModuleCat.of R R) m := by
                  congr 1
                  refine TopCat.ext fun z ↦ Subtype.ext ?_
                  simp only [TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply,
                    ContinuousMap.coe_mk]
                  rw [coe_preimageSMul_apply (univ : Set B) hp γ ⟨z.1.snd, mem_univ _⟩]
                  exact congrArg Function.Pullback.snd (coe_preimageSMul_apply (univ : Set X)
                    hpull γ z)
                simpa only [cellularChainRepresentation_apply, ModuleCat.hom_comp] using
                  congrArg ModuleCat.Hom.hom (h1.symm.trans (heq.trans h2)) } ≫
          eqToHom (cellularChainComplexRep_X (univ : Set B) hp R m).symm
      comm' i j hij := by
        simp only [ComplexShape.down_Rel] at hij
        subst i
        apply (forget₂ (Rep.{w} R G) (ModuleCat.{w} R)).map_injective
        simp only [cellularChainComplexRep_d, Functor.map_comp, eqToHom_map, Category.assoc]
        simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        have hf1 : (forget₂ (Rep R G) (ModuleCat R)).map
            (cellularDifferentialRep (univ : Set X) hpull R j) =
            cellularDifferential
              ((Function.Pullback.fst : Function.Pullback (baseMapOfUnivHom g) p → X) ⁻¹' univ)
              (ModuleCat.of R R) j := by
          rw [Rep.forget₂_moduleCat_map, cellularDifferentialRep_hom_toLinearMap,
            ModuleCat.ofHom_hom]
        have hf2 : (forget₂ (Rep R G) (ModuleCat R)).map
            (cellularDifferentialRep (univ : Set B) hp R j) =
            cellularDifferential (p ⁻¹' univ) (ModuleCat.of R R) j := by
          rw [Rep.forget₂_moduleCat_map, cellularDifferentialRep_hom_toLinearMap,
            ModuleCat.ofHom_hom]
        simp only [Category.assoc]
        rw [hf1, hf2, Rep.forget₂_moduleCat_map, Rep.forget₂_moduleCat_map]
        change eqToHom _ ≫
            cellularChainGroupMap _ _ sndCell (ModuleCat.of R R) (j + 1) ≫
            cellularDifferential (p ⁻¹' univ) (ModuleCat.of R R) j ≫ eqToHom _ =
          eqToHom _ ≫
            cellularDifferential _ (ModuleCat.of R R) j ≫
            cellularChainGroupMap _ _ sndCell (ModuleCat.of R R) j ≫ eqToHom _
        rw [reassoc_of% (cellularChainGroupMap_comp_cellularDifferential _ _ sndCell
          (ModuleCat.of R R) j)] }

/-- **A $d$-essential cellular map into a classifying CW complex**
(`TauCeti.IsDEssentialCellularMap`): given a quotient covering $p : E \to B$ with contractible
cover (`ContractibleSpace (p ⁻¹' univ)`) and a cellular map $g : X \to B$, $g$ is *$d$-essential
over $R$* if there exists a coefficient representation $V \in \mathrm{Rep}_R(G)$ for which the
induced map on equivariant cellular cohomology
$H^d(G; V) \cong H^d(\mathrm{Hom}_{R[G]}(C_*(E), V)) \longrightarrow
H^d(\mathrm{Hom}_{R[G]}(C_*(\overline{X}), V))$ is nonzero. -/
def IsDEssentialCellularMap {g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)}
    (hg : IsCellular (univ : Set X) (univ : Set B) g) (hp : IsQuotientCoveringMap p G)
    (R : Type w) [CommRing R] (d : ℕ) : Prop :=
  let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
    pullbackMulAction hp (baseMapOfUnivHom g)
  ∃ V : Rep.{w} R G,
    HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor R V).map
        (pullbackCellularChainMapRep hg hp R).op) d ≠ 0

/-- Definitional unfolding of `TauCeti.IsDEssentialCellularMap`. -/
theorem isDEssentialCellularMap_def {g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)}
    (hg : IsCellular (univ : Set X) (univ : Set B) g) (hp : IsQuotientCoveringMap p G)
    (R : Type w) [CommRing R] (d : ℕ) :
    let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
      pullbackMulAction hp (baseMapOfUnivHom g)
    IsDEssentialCellularMap hg hp R d =
      (∃ V : Rep.{w} R G,
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor R V).map
            (pullbackCellularChainMapRep hg hp R).op) d ≠ 0) :=
  (rfl)

/-- Equivalence unfolding `TauCeti.IsDEssentialCellularMap`. -/
@[simp]
theorem isDEssentialCellularMap_iff {g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)}
    (hg : IsCellular (univ : Set X) (univ : Set B) g) (hp : IsQuotientCoveringMap p G)
    (R : Type w) [CommRing R] (d : ℕ) :
    let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
      pullbackMulAction hp (baseMapOfUnivHom g)
    IsDEssentialCellularMap hg hp R d ↔
      ∃ V : Rep.{w} R G,
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor R V).map
            (pullbackCellularChainMapRep hg hp R).op) d ≠ 0 :=
  Iff.rfl

/-- **Cell-count lower bound for $d$-essential cellular maps.** Let $p : E \to B$ be a quotient
covering map of a Hausdorff CW complex $B$ with contractible total space `p ⁻¹' univ`, let
$g : X \to B$ be a $d$-essential cellular map over a field $K$, and assume
`Rep.HasBoundedSubmoduleProjectivity K G n` holds. Then in every intermediate dimension
$0 < k < d$, the CW complex $X$ has strictly more than $n$ cells of dimension $k$. -/
theorem lt_card_cell_of_isDEssentialCellularMap {K : Type w} [Field K]
    {g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)}
    (hg : IsCellular (univ : Set X) (univ : Set B) g) (hp : IsQuotientCoveringMap p G)
    [ContractibleSpace (p ⁻¹' (univ : Set B))]
    {d : ℕ} (hess : IsDEssentialCellularMap hg hp K d)
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity K G n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (n : ℕ∞) < ENat.card (cell (univ : Set X) k) := by
  by_contra! hle
  let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
    pullbackMulAction hp (baseMapOfUnivHom g)
  obtain ⟨V, hVne⟩ := hess
  let hpull := isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous
  let C_X := cellularChainComplexRep (univ : Set X) hpull K
  let C_B := cellularChainComplexRep (univ : Set B) hp K
  let e_k : C_X.X k ≅ Rep.free K G (cell (univ : Set X) k) :=
    cellularChainComplexRepXIsoFree (univ : Set X) hpull K k
  let e_km1 : C_X.X (k - 1) ≅ Rep.free K G (cell (univ : Set X) (k - 1)) :=
    cellularChainComplexRepXIsoFree (univ : Set X) hpull K (k - 1)
  let α : Rep.free K G (cell (univ : Set X) k) ⟶ Rep.free K G (cell (univ : Set X) (k - 1)) :=
    e_k.inv ≫ C_X.d k (k - 1) ≫ e_km1.hom
  have : Projective (Limits.image α) :=
    (Rep.hasBoundedSubmoduleProjectivity_of_field_iff.mp hprop) _ _ hle α
  let arrowIso : Arrow.mk (C_X.d k (k - 1)) ≅ Arrow.mk α :=
    Arrow.isoMk e_k e_km1 (by simp [α])
  let imgIso : Limits.image α ≅ Limits.image (C_X.d k (k - 1)) :=
    Limits.IsImage.isoExt (Limits.Image.isImage α)
      ((Limits.Image.isImage (C_X.d k (k - 1))).ofArrowIso arrowIso.hom)
  have : Projective (Limits.image (C_X.d k (k - 1))) := Projective.of_iso imgIso inferInstance
  let P_B : ProjectiveResolution (Rep.trivial K G K) := cellularResolution (univ : Set B) hp K
  have hexact : ∀ i, k ≤ i → (C_B.sc i).Exact := fun i hi ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hexP : (P_B.complex.sc (m + 1)).Exact := by
      rw [← P_B.complex.exactAt_iff (m + 1),
        P_B.complex.exactAt_iff' (m + 2) (m + 1) m (by simp) (by simp)]
      exact P_B.exact_succ m
    change ((cellularChainComplexRep (univ : Set B) hp K).sc (m + 1)).Exact
    rwa [← cellularResolution_complex (univ : Set B) hp K]
  exact hVne (ChainComplex.homologyMap_linearYonedaFunctor_eq_zero_of_projective_image K
    (pullbackCellularChainMapRep hg hp K) hk0 (fun i _ ↦ inferInstance) hexact V hkd)

omit [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace E] [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]
  [Group G] [MulAction G E] in
/-- Precomposing an $R$-valued cellular cochain of $Y$ with the covering projection identifies
`cellularCochainComplex (univ : Set Y)` with the $H$-invariant cochains
`(cellularChainComplexRep (univ : Set Y) hH R).linearYonedaObj R (Rep.trivial R H R)`. -/
def cellularCochainComplexIsoLinearYonedaTrivial {Y Z H : Type w} [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] [TopologicalSpace Z] {q : Z → Y} [Group H] [MulAction H Z]
    (hH : IsQuotientCoveringMap q H) (R : Type w) [CommRing R] :
    cellularCochainComplex (univ : Set Y) (ModuleCat.of R R) R (ModuleCat.of R R) ≅
      (cellularChainComplexRep (univ : Set Y) hH R).linearYonedaObj R (Rep.trivial R H R) := by
  let _ := cwComplexPreimage (univ : Set Y) hH.isCoveringMap
  have _ := hH.isCoveringMap.t2Space
  let qCell := isCellular_restrictPreimage (univ : Set Y) hH.isCoveringMap
  let fObj (m : ℕ) : ((cellularChainComplex (univ : Set Y) (ModuleCat.of R R)).X m ⟶
      ModuleCat.of R R) →ₗ[R]
      (Rep.of (cellularChainRepresentation (univ : Set Y) hH R m) ⟶ Rep.trivial R H R) :=
    { toFun φ :=
        Rep.ofHom
          { toLinearMap :=
              (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m ≫
                eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m).symm ≫
                φ).hom
            isIntertwining' γ := LinearMap.ext fun c ↦ by
              simp only [LinearMap.comp_apply, cellularChainRepresentation_apply]
              have hcomp_eq :
                  preimageSMul (univ : Set Y) hH γ ≫
                      TopCat.ofHom ⟨(univ : Set Y).restrictPreimage q,
                        hH.isCoveringMap.continuous.restrictPreimage⟩ =
                    TopCat.ofHom ⟨(univ : Set Y).restrictPreimage q,
                      hH.isCoveringMap.continuous.restrictPreimage⟩ := by
                refine TopCat.ext fun x ↦ Subtype.ext ?_
                change q (preimageSMul (univ : Set Y) hH γ x).1 = q x.1
                rw [coe_preimageSMul_apply (univ : Set Y) hH γ x, hH.map_smul γ]
              have h1 := cellularChainGroupMap_comp _ _
                (isCellular_preimageSMul (univ : Set Y) hH γ) _ qCell (ModuleCat.of R R) m
              have h2 : cellularChainGroupMap _ _
                  (IsCellular.comp _ _ (isCellular_preimageSMul (univ : Set Y) hH γ) qCell)
                  (ModuleCat.of R R) m =
                cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m := by
                congr 1
              have h3 := congrArg (fun u ↦ (u ≫
                eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m).symm ≫
                φ).hom c) (h1.symm.trans h2)
              simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply] at h3 ⊢
              exact h3 }
      map_add' _ _ := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        rfl
      map_smul' _ _ := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        rfl }
  have hfObj_bij (m : ℕ) : Function.Bijective (fObj m) := by
    choose s hs using fun i ↦
      exists_cellPreimageEquiv_fst_eq (univ : Set Y) hH.isCoveringMap hH.surjective (n := m) i
    have hs_map : ∀ i : cell (univ : Set Y) m,
        cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m
          (cellularChainBasis (q ⁻¹' univ) R m (s i)) =
        cellularChainBasis (univ : Set Y) R m i := fun i ↦
      cellularChainGroupMap_cellularChainBasis _ _ qCell R fun x hx _ ↦ by
        have h1 := apply_map_cellPreimageEquiv_symm (C := (univ : Set Y)) hH.isCoveringMap
          (cellPreimageEquiv (univ : Set Y) hH.isCoveringMap m (s i)) hx
        rw [Equiv.symm_apply_apply, hs i] at h1
        exact h1
    constructor
    · intro φ₁ φ₂ hφ
      let eCX : cellularChainGroup (univ : Set Y) (ModuleCat.of R R) m ⟶
          (cellularChainComplex (univ : Set Y) (ModuleCat.of R R)).X m :=
        eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m).symm
      have hbasis : (eCX ≫ φ₁).hom = (eCX ≫ φ₂).hom := by
        refine (cellularChainBasis (univ : Set Y) R m).ext fun i ↦ ?_
        have hc := congrArg (fun ψ : Rep.of (cellularChainRepresentation (univ : Set Y) hH R m)
            ⟶ Rep.trivial R H R ↦ ψ.hom (cellularChainBasis (q ⁻¹' univ) R m (s i))) hφ
        change (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m ≫ eCX ≫ φ₁).hom
            (cellularChainBasis (q ⁻¹' univ) R m (s i)) =
          (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m ≫ eCX ≫ φ₂).hom
            (cellularChainBasis (q ⁻¹' univ) R m (s i)) at hc
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc ⊢
        change (φ₁.hom (eCX.hom (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m
            (cellularChainBasis (q ⁻¹' univ) R m (s i))))) =
          (φ₂.hom (eCX.hom (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m
            (cellularChainBasis (q ⁻¹' univ) R m (s i))))) at hc
        rwa [hs_map i] at hc
      exact (cancel_epi eCX).mp (ModuleCat.hom_ext hbasis)
    · intro ψ'
      let linBase : (cellularChainGroup (univ : Set Y) (ModuleCat.of R R) m : ModuleCat R) →ₗ[R]
          R :=
        (cellularChainBasis (univ : Set Y) R m).constr R fun i ↦
          ψ'.hom (cellularChainBasis (q ⁻¹' univ) R m (s i))
      let linHom : cellularChainGroup (univ : Set Y) (ModuleCat.of R R) m ⟶ ModuleCat.of R R :=
        ModuleCat.ofHom linBase
      refine ⟨eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m) ≫ linHom, ?_⟩
      refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
        (cellularChainBasis (q ⁻¹' univ) R m).ext fun c ↦ ?_
      let _ := cellPreimageMulAction (univ : Set Y) hH m
      obtain ⟨⟨i, γ⟩, rfl⟩ := (sigmaSMulLiftEquiv (univ : Set Y) hH s hs).surjective c
      rw [sigmaSMulLiftEquiv_apply]
      have hact : ψ'.hom (cellularChainBasis (q ⁻¹' univ) R m (γ • s i)) =
          ψ'.hom (cellularChainBasis (q ⁻¹' univ) R m (s i)) := by
        rw [← cellularChainRepresentation_cellularChainBasis (univ : Set Y) hH R γ (s i)]
        have htriv := LinearMap.congr_fun (ψ'.hom.2 γ)
          (cellularChainBasis (q ⁻¹' univ) R m (s i))
        simpa only [LinearMap.comp_apply, Representation.trivial_apply,
          Representation.IntertwiningMap.coe_toLinearMap] using htriv
      have hmap_γ : cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m
          (cellularChainBasis (q ⁻¹' univ) R m (γ • s i)) =
        cellularChainBasis (univ : Set Y) R m i := by
        refine cellularChainGroupMap_cellularChainBasis _ _ qCell R fun x hx _ ↦ ?_
        rw [map_smul_cellPreimage (univ : Set Y) hH γ (s i) x]
        change q (γ • _) = _
        rw [hH.map_smul]
        have h1 := apply_map_cellPreimageEquiv_symm (C := (univ : Set Y)) hH.isCoveringMap
          (cellPreimageEquiv (univ : Set Y) hH.isCoveringMap m (s i)) hx
        rw [Equiv.symm_apply_apply, hs i] at h1
        exact h1
      have hcomp : cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m ≫
          eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m).symm ≫
          eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m) ≫ linHom =
        cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m ≫ linHom := by
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      change (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m ≫
          eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m).symm ≫
          eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) m) ≫ linHom).hom
          (cellularChainBasis (q ⁻¹' univ) R m (γ • s i)) = _
      rw [hcomp, ModuleCat.hom_comp, LinearMap.comp_apply]
      change linBase (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) m
        (cellularChainBasis (q ⁻¹' univ) R m (γ • s i))) = _
      rw [hmap_γ, Module.Basis.constr_basis]
      exact hact.symm
  let compEquiv (m : ℕ) :
      (Rep.of (cellularChainRepresentation (univ : Set Y) hH R m) ⟶ Rep.trivial R H R) ≃ₗ[R]
        ((cellularChainComplexRep (univ : Set Y) hH R).X m ⟶ Rep.trivial R H R) :=
    { toFun ψ := eqToHom (cellularChainComplexRep_X (univ : Set Y) hH R m) ≫ ψ
      invFun ψ := eqToHom (cellularChainComplexRep_X (univ : Set Y) hH R m).symm ≫ ψ
      left_inv ψ := by
        dsimp only; rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      right_inv ψ := by
        dsimp only; rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
      map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _ }
  refine HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ ((LinearEquiv.ofBijective (fObj m) (hfObj_bij m)).trans (compEquiv m)).toModuleIso)
    (fun i j hij ↦ by
      simp only [ComplexShape.up_Rel] at hij
      subst j
      refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
      let φ' : (cellularChainComplex (univ : Set Y) (ModuleCat.of R R)).X i ⟶ ModuleCat.of R R := φ
      refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun c ↦ ?_
      have hdiff_eq :
          cellularDifferential (q ⁻¹' univ) (ModuleCat.of R R) i ≫
              cellularChainGroupMap _ _ qCell (ModuleCat.of R R) i ≫
              eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) i).symm ≫ φ' =
            cellularChainGroupMap _ _ qCell (ModuleCat.of R R) (i + 1) ≫
              eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) (i + 1)).symm ≫
              (cellularChainComplex (univ : Set Y) (ModuleCat.of R R)).d (i + 1) i ≫ φ' := by
        rw [cellularChainComplex_d]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% (cellularChainGroupMap_comp_cellularDifferential _ _ qCell
          (ModuleCat.of R R) i)]
      have hLHS : (((((LinearEquiv.ofBijective (fObj i) (hfObj_bij i)).trans
            (compEquiv i)).toModuleIso.hom ≫
            ((cellularChainComplexRep (univ : Set Y) hH R).linearYonedaObj R
              (Rep.trivial R H R)).d i (i + 1)).hom φ).hom) c =
          ((cellularChainComplexRep (univ : Set Y) hH R).d (i + 1) i ≫
            eqToHom (cellularChainComplexRep_X (univ : Set Y) hH R i) ≫ fObj i φ').hom c := rfl
      have hRHS : ((((cellularCochainComplex (univ : Set Y) (ModuleCat.of R R) R
            (ModuleCat.of R R)).d i (i + 1) ≫
            ((LinearEquiv.ofBijective (fObj (i + 1)) (hfObj_bij (i + 1))).trans
              (compEquiv (i + 1))).toModuleIso.hom).hom φ).hom) c =
          (eqToHom (cellularChainComplexRep_X (univ : Set Y) hH R (i + 1)) ≫
            fObj (i + 1) ((cellularChainComplex (univ : Set Y) (ModuleCat.of R R)).d (i + 1) i ≫
              φ')).hom c := rfl
      refine hLHS.trans (Eq.trans ?_ hRHS.symm)
      rw [cellularChainComplexRep_d]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hrep : (cellularDifferentialRep (univ : Set Y) hH R i ≫ fObj i φ').hom =
          (fObj (i + 1) ((cellularChainComplex (univ : Set Y) (ModuleCat.of R R)).d (i + 1) i ≫
            φ')).hom := by
        apply Representation.IntertwiningMap.ext
        rw [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
          cellularDifferentialRep_hom_toLinearMap]
        change (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) i ≫
              eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) i).symm ≫ φ').hom
              ∘ₗ (cellularDifferential (q ⁻¹' univ) (ModuleCat.of R R) i).hom =
            (cellularChainGroupMap _ _ qCell (ModuleCat.of R R) (i + 1) ≫
              eqToHom (cellularChainComplex_X (univ : Set Y) (ModuleCat.of R R) (i + 1)).symm ≫
              (cellularChainComplex (univ : Set Y) (ModuleCat.of R R)).d (i + 1) i ≫ φ').hom
        rw [← ModuleCat.hom_comp, hdiff_eq]
      exact congrArg (fun u : Representation.IntertwiningMap _ _ ↦
        u ((eqToHom (cellularChainComplexRep_X (univ : Set Y) hH R (i + 1))).hom c)) hrep)

/-- Naturality of `TauCeti.cellularCochainComplexIsoLinearYonedaTrivial` with respect to
`TauCeti.pullbackCellularChainMapRep` for any cellular map $g : X \to B$. -/
theorem cellularCochainComplexMap_comp_isoLinearYonedaTrivial
    {g : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B)}
    (hg : IsCellular (univ : Set X) (univ : Set B) g) (hp : IsQuotientCoveringMap p G)
    (R : Type w) [CommRing R] :
    let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
      pullbackMulAction hp (baseMapOfUnivHom g)
    CategoryStruct.comp
      (cellularCochainComplexMap (univ : Set X) (univ : Set B) hg
        (ModuleCat.of R R) R (ModuleCat.of R R))
      (cellularCochainComplexIsoLinearYonedaTrivial
        (isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous) R).hom =
    CategoryStruct.comp
      (cellularCochainComplexIsoLinearYonedaTrivial hp R).hom
      ((TauCeti.ChainComplex.linearYonedaFunctor R (Rep.trivial R G R)).map
        (pullbackCellularChainMapRep hg hp R).op) := by
  let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
    pullbackMulAction hp (baseMapOfUnivHom g)
  let hpull := isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous
  let _ := cwComplexPreimage (univ : Set X) hpull.isCoveringMap
  let _ := cwComplexPreimage (univ : Set B) hp.isCoveringMap
  have _ := hpull.isCoveringMap.t2Space
  have _ := hp.isCoveringMap.t2Space
  refine HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
  let φ' : (cellularChainComplex (univ : Set B) (ModuleCat.of R R)).X m ⟶ ModuleCat.of R R := φ
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun c ↦ ?_
  have hmap : cellularChainGroupMap _ _
      (isCellular_restrictPreimage (univ : Set X) hpull.isCoveringMap) (ModuleCat.of R R) m ≫
      cellularChainGroupMap _ _ hg (ModuleCat.of R R) m =
    cellularChainGroupMap _ _ (isCellular_pullback_snd hg hp) (ModuleCat.of R R) m ≫
      cellularChainGroupMap _ _ (isCellular_restrictPreimage (univ : Set B) hp.isCoveringMap)
        (ModuleCat.of R R) m := by
    rw [← cellularChainGroupMap_comp, ← cellularChainGroupMap_comp]
    congr 1
    exact TopCat.ext fun z ↦ Subtype.ext z.1.2
  have hmor :
      cellularChainGroupMap _ _ (isCellular_restrictPreimage (univ : Set X) hpull.isCoveringMap)
          (ModuleCat.of R R) m ≫
        eqToHom (cellularChainComplex_X (univ : Set X) (ModuleCat.of R R) m).symm ≫
        (cellularChainComplexMap (univ : Set X) (univ : Set B) hg (ModuleCat.of R R)).f m ≫ φ' =
      cellularChainGroupMap _ _ (isCellular_pullback_snd hg hp) (ModuleCat.of R R) m ≫
        cellularChainGroupMap _ _ (isCellular_restrictPreimage (univ : Set B) hp.isCoveringMap)
          (ModuleCat.of R R) m ≫
        eqToHom (cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) m).symm ≫ φ' := by
    rw [cellularChainComplexMap_f]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% hmap]
  have heval := congrArg (fun u ↦ u.hom
    ((eqToHom (cellularChainComplexRep_X (univ : Set X) hpull R m)).hom c)) hmor
  have hLHS : (((((cellularCochainComplexMap (univ : Set X) (univ : Set B) hg
        (ModuleCat.of R R) R (ModuleCat.of R R) ≫
        (cellularCochainComplexIsoLinearYonedaTrivial hpull R).hom).f m).hom φ).hom) : _ →ₗ[R] _)
        c =
      (cellularChainGroupMap _ _ (isCellular_restrictPreimage (univ : Set X) hpull.isCoveringMap)
          (ModuleCat.of R R) m ≫
        eqToHom (cellularChainComplex_X (univ : Set X) (ModuleCat.of R R) m).symm ≫
        (cellularChainComplexMap (univ : Set X) (univ : Set B) hg (ModuleCat.of R R)).f m ≫
        φ').hom ((eqToHom (cellularChainComplexRep_X (univ : Set X) hpull R m)).hom c) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      cellularCochainComplexMap_f_apply]
    rfl
  have hRHS_step : ((((((cellularCochainComplexIsoLinearYonedaTrivial hp R).hom ≫
        (TauCeti.ChainComplex.linearYonedaFunctor R (Rep.trivial R G R)).map
          (pullbackCellularChainMapRep hg hp R).op).f m).hom φ).hom) : _ →ₗ[R] _) c =
      (cellularChainGroupMap _ _ (isCellular_restrictPreimage (univ : Set B) hp.isCoveringMap)
          (ModuleCat.of R R) m ≫
        eqToHom (cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) m).symm ≫ φ').hom
        ((eqToHom (cellularChainComplexRep_X (univ : Set B) hp R m)).hom
          (((pullbackCellularChainMapRep hg hp R).f m).hom c)) := rfl
  have heq_cancel : ∀ z,
      (eqToHom (cellularChainComplexRep_X (univ : Set B) hp R m)).hom
        ((eqToHom (cellularChainComplexRep_X (univ : Set B) hp R m).symm).hom z) = z := fun z ↦ by
    have h : eqToHom (cellularChainComplexRep_X (univ : Set B) hp R m).symm ≫
        eqToHom (cellularChainComplexRep_X (univ : Set B) hp R m) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id,
      Representation.IntertwiningMap.id_apply] using congrArg (fun u ↦ u.hom z) h
  have hpull_eval :
      (eqToHom (cellularChainComplexRep_X (univ : Set B) hp R m)).hom
        (((pullbackCellularChainMapRep hg hp R).f m).hom c) =
      (cellularChainGroupMap _ _ (isCellular_pullback_snd hg hp) (ModuleCat.of R R) m).hom
        ((eqToHom (cellularChainComplexRep_X (univ : Set X) hpull R m)).hom c) :=
    heq_cancel _
  have hRHS : ((((((cellularCochainComplexIsoLinearYonedaTrivial hp R).hom ≫
        (TauCeti.ChainComplex.linearYonedaFunctor R (Rep.trivial R G R)).map
          (pullbackCellularChainMapRep hg hp R).op).f m).hom φ).hom) : _ →ₗ[R] _) c =
      (cellularChainGroupMap _ _ (isCellular_pullback_snd hg hp) (ModuleCat.of R R) m ≫
        cellularChainGroupMap _ _ (isCellular_restrictPreimage (univ : Set B) hp.isCoveringMap)
          (ModuleCat.of R R) m ≫
        eqToHom (cellularChainComplex_X (univ : Set B) (ModuleCat.of R R) m).symm ≫ φ').hom
        ((eqToHom (cellularChainComplexRep_X (univ : Set X) hpull R m)).hom c) := by
    rw [hRHS_step, hpull_eval]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact hLHS.trans (heval.trans hRHS.symm)

/-- **Cell-count lower bound from a nonzero pullback on singular cohomology over a field.** Let
$p : E \to B$ be a quotient covering map of a Hausdorff CW complex $B$ with contractible cover
`p ⁻¹' univ`, let $X$ be a Hausdorff CW complex, let $K$ be a field with
`Rep.HasBoundedSubmoduleProjectivity K G n`, and let $f : C(X, B)$ be any continuous map (not
assumed cellular) whose induced map on $K$-singular cohomology $f^* : H^d(B; K) \to H^d(X; K)$ is
nonzero. Then for every $0 < k < d$, $X$ has strictly more than $n$ cells of dimension $k$. -/
theorem lt_card_cell_of_singularCohomologyMap_ne_zero {K : Type w} [Field K]
    (hp : IsQuotientCoveringMap p G) [ContractibleSpace (p ⁻¹' (univ : Set B))]
    (f : C(X, B)) {d : ℕ}
    (hf : TopCat.singularCohomologyMap
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom f) d ≠ 0)
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity K G n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (n : ℕ∞) < ENat.card (cell (univ : Set X) k) := by
  let eX : TopCat.of (univ : Set X) ≅ TopCat.of X := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  let eB : TopCat.of (univ : Set B) ≅ TopCat.of B := TopCat.isoOfHomeo (Homeomorph.Set.univ B)
  let fUniv : TopCat.of (univ : Set X) ⟶ TopCat.of (univ : Set B) :=
    eX.hom ≫ TopCat.ofHom f ≫ eB.inv
  obtain ⟨g, hg, hfg⟩ := exists_isCellular_homotopic fUniv
  have hf_eq : TopCat.ofHom f = eX.inv ≫ fUniv ≫ eB.hom := by simp [fUniv]
  have hhom : TopCat.Homotopy fUniv g := hfg.some
  have hg_sing_ne : TopCat.singularCohomologyMap
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) g d ≠ 0 := fun hg0 ↦ hf <| by
    rw [hf_eq, TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp,
      hhom.congr_singularCohomologyMap, hg0, comp_zero, zero_comp]
  have hg_pair_ne : TopPair.singularCohomologyMap
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      (complexBasePairMap (univ : Set X) (univ : Set B) hg) d ≠ 0 := fun hpair0 ↦ hg_sing_ne <| by
    have hnat := TopPair.singularCohomologyπ_naturality
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
      (complexBasePairMap (univ : Set X) (univ : Set B) hg) d
    rw [complexBasePairMap_fst, hpair0, zero_comp] at hnat
    exact (cancel_epi ((complexBasePair (univ : Set B)).singularCohomologyπ
      (ModuleCat.of K K) K (ModuleCat.of K K) d)).mp (hnat.trans comp_zero.symm)
  have hg_cell_ne : cellularCohomologyMap (univ : Set X) (univ : Set B) hg
      (ModuleCat.of K K) K (ModuleCat.of K K) d ≠ 0 := fun hcell0 ↦ hg_pair_ne <| by
    refine ModuleCat.hom_ext <| LinearMap.ext fun β ↦ ?_
    obtain ⟨α, rfl⟩ := (cellularSingularCohomologyFieldEquiv (univ : Set B)
      (ModuleCat.of K K) (ModuleCat.of K K) d).surjective β
    have hnat_eq := cellularSingularCohomologyFieldEquiv_naturality (univ : Set X) (univ : Set B) hg
      (ModuleCat.of K K) (ModuleCat.of K K) d α
    have h0 : cellularCohomologyMap (univ : Set X) (univ : Set B) hg
        (ModuleCat.of K K) K (ModuleCat.of K K) d α = 0 := by rw [hcell0]; rfl
    rw [h0, map_zero] at hnat_eq
    exact hnat_eq.symm
  have hess : IsDEssentialCellularMap hg hp K d := by
    let _ : MulAction G (Function.Pullback (baseMapOfUnivHom g) p) :=
      pullbackMulAction hp (baseMapOfUnivHom g)
    refine ⟨Rep.trivial K G K, fun htriv0 ↦ hg_cell_ne ?_⟩
    rw [cellularCohomologyMap_def]
    have hcomm := HomologicalComplex.homologyMap_comp _ _ d |>.symm.trans
      ((congrArg (HomologicalComplex.homologyMap · d)
        (cellularCochainComplexMap_comp_isoLinearYonedaTrivial hg hp K)).trans
        (HomologicalComplex.homologyMap_comp _ _ d))
    let isoPull := (HomologicalComplex.homologyFunctor _ _ d).mapIso
      (cellularCochainComplexIsoLinearYonedaTrivial
        (isQuotientCoveringMap_pullback_fst hp (baseMapOfUnivHom g).continuous) K)
    have hcomm0 : CategoryStruct.comp
        (HomologicalComplex.homologyMap
          (cellularCochainComplexMap (univ : Set X) (univ : Set B) hg
            (ModuleCat.of K K) K (ModuleCat.of K K)) d)
        isoPull.hom = CategoryStruct.comp 0 isoPull.hom := by
      refine hcomm.trans ?_
      erw [htriv0, comp_zero, zero_comp]
    exact (cancel_mono isoPull.hom).mp hcomm0
  exact lt_card_cell_of_isDEssentialCellularMap hg hp hess hprop hk0 hkd

/-- **Cell-count lower bound from a nonzero pushforward on singular homology over a field.** Under
the hypotheses of `TauCeti.lt_card_cell_of_singularCohomologyMap_ne_zero`, if
$f_* : H_d(X; K) \to H_d(B; K)$ is nonzero, then in every intermediate dimension $0 < k < d$,
$X$ has strictly more than $n$ cells of dimension $k$. -/
theorem lt_card_cell_of_singularHomologyMap_ne_zero {K : Type w} [Field K]
    (hp : IsQuotientCoveringMap p G) [ContractibleSpace (p ⁻¹' (univ : Set B))]
    (f : C(X, B)) {d : ℕ}
    (hf : ((singularHomologyFunctor (ModuleCat.{w} K) d).obj (ModuleCat.of K K)).map
      (TopCat.ofHom f) ≠ 0)
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity K G n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (n : ℕ∞) < ENat.card (cell (univ : Set X) k) := by
  have hcoh : TopCat.singularCohomologyMap
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom f) d ≠ 0 := by
    intro hcoh0
    apply hf
    refine ModuleCat.hom_ext <| LinearMap.ext fun μ ↦ ?_
    by_contra hμ
    have hnotMem : (((singularHomologyFunctor (ModuleCat.{w} K) d).obj (ModuleCat.of K K)).map
        (TopCat.ofHom f)).hom μ ∉ (⊥ : Submodule K _) := by simpa using hμ
    obtain ⟨φ, hφ_ne, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnotMem
      (Module.Projective.of_basis (Module.Basis.ofVectorSpace K _))
    let α := ((TopCat.of B).singularCohomologyDualEquiv (k := K) d).symm φ
    have hnat := (TopCat.of X).singularCohomologyDualEquiv_singularCohomologyMap
      (TopCat.ofHom f) d α
    have hα0 : TopCat.singularCohomologyMap (TopCat.ofHom f) d α = 0 := by rw [hcoh0]; rfl
    rw [hα0, map_zero, LinearEquiv.apply_symm_apply] at hnat
    exact hφ_ne (LinearMap.congr_fun hnat.symm μ)
  exact lt_card_cell_of_singularCohomologyMap_ne_zero hp f hcoh hprop hk0 hkd

end EssentialCellular

section ClassifyingEssential

/-- Specialization of `TauCeti.lt_card_cell_of_singularHomologyMap_ne_zero` to maps into Milnor's
classifying space `TauCeti.classifyingSpace G`. -/
theorem lt_card_cell_of_classifyingSpace_singularHomologyMap_ne_zero {X G K : Type w}
    [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] [Group G]
    [Field K] (f : C(X, classifyingSpace G)) {d : ℕ}
    (hf : ((singularHomologyFunctor (ModuleCat.{w} K) d).obj (ModuleCat.of K K)).map
      (TopCat.ofHom f) ≠ 0)
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity K G n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (n : ℕ∞) < ENat.card (cell (univ : Set X) k) := by
  have hcontr : ContractibleSpace
      ((classifyingSpaceProj G) ⁻¹' (univ : Set (classifyingSpace G))) := by
    let e1 : ((classifyingSpaceProj G) ⁻¹' (univ : Set (classifyingSpace G))) ≃ₜ
        (univ : Set (universalGSpace G)) :=
      Homeomorph.setCongr preimage_univ
    let e2 : (univ : Set (universalGSpace G)) ≃ₜ universalGSpace G :=
      Homeomorph.Set.univ (universalGSpace G)
    exact @Homeomorph.contractibleSpace _ _ _ _ (instContractibleSpaceUniversalGSpace G)
      (e1.trans e2)
  exact @lt_card_cell_of_singularHomologyMap_ne_zero X (universalGSpace G) (classifyingSpace G) G
    _ _ _ _ _ _ _ (classifyingSpaceProj G) _ _ K _
    (isQuotientCoveringMap_classifyingSpaceProj G) hcontr f d hf n hprop k hk0 hkd

end ClassifyingEssential

section MorseCriticalBound

/-- **Morse critical-point lower bound for maps essential on homology.** Let $M$ be a compact
boundaryless smooth manifold with a Morse function $\psi : M \to \mathbb{R}$, let $p : E \to B$ be
a quotient covering map of a Hausdorff CW complex $B$ with contractible cover `p ⁻¹' univ` (for
instance $B = \mathrm{classifyingSpace}(G)$ or any cellular $K(G, 1)$), let $K$ be a field with
`Rep.HasBoundedSubmoduleProjectivity K G n`, and let $f : C(M, B)$ induce a nonzero pushforward
$f_* : H_d(M; K) \to H_d(B; K)$. Then for every intermediate index $0 < k < d$, $\psi$ has strictly
more than $n$ critical points of Morse index $k$. -/
theorem IsMorse.lt_criticalCount_of_singularHomologyMap_ne_zero
    {E_M H_M : Type*} {M E B G K : Type w} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M} [TopologicalSpace M]
    [ChartedSpace H_M M] [FiniteDimensional ℝ E_M] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] {ψ : M → ℝ} (hψ : IsMorse I ψ)
    [TopologicalSpace E] [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]
    {p : E → B} [Group G] [MulAction G E] (hp : IsQuotientCoveringMap p G)
    [ContractibleSpace (p ⁻¹' (univ : Set B))] [Field K]
    (f : C(M, B)) {d : ℕ}
    (hf : ((singularHomologyFunctor (ModuleCat.{w} K) d).obj (ModuleCat.of K K)).map
      (TopCat.ofHom f) ≠ 0)
    {n : ℕ} (hprop : Rep.HasBoundedSubmoduleProjectivity K G n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (n : ℕ∞) < criticalCount I ψ k := by
  obtain ⟨W, _, _, _, _, ⟨eWM⟩, hcount⟩ := hψ.exists_finite_cwComplex_homotopyEquiv
  have hfW : ((singularHomologyFunctor (ModuleCat.{w} K) d).obj (ModuleCat.of K K)).map
      (TopCat.ofHom (f.comp eWM.toFun)) ≠ 0 := by
    intro h0
    apply hf
    have _ : IsIso (((singularHomologyFunctor (ModuleCat.{w} K) d).obj (ModuleCat.of K K)).map
        (TopCat.ofHom eWM.toFun)) :=
      (eWM.singularHomologyIso_hom (ModuleCat.of K K) d) ▸
        (inferInstance : IsIso (eWM.singularHomologyIso (ModuleCat.of K K) d).hom)
    have hcomp : TopCat.ofHom (f.comp eWM.toFun) = TopCat.ofHom eWM.toFun ≫ TopCat.ofHom f := rfl
    rw [hcomp, Functor.map_comp] at h0
    exact (cancel_epi (((singularHomologyFunctor (ModuleCat.{w} K) d).obj (ModuleCat.of K K)).map
      (TopCat.ofHom eWM.toFun))).mp (h0.trans (comp_zero).symm)
  obtain ⟨ek⟩ := hcount k
  rw [criticalCount_def, ← ENat.card_coe_set_eq, ← ENat.card_congr ek]
  exact lt_card_cell_of_singularHomologyMap_ne_zero hp (f.comp eWM.toFun) hfW hprop hk0 hkd

end MorseCriticalBound

end TauCeti

/-! ### Part 5: Separating `[Nontrivial]` Witnesses for `Rep.HasBoundedSubmoduleProjectivity` -/

namespace Rep

/-- **Positive `[Nontrivial]` witness for `Rep.HasBoundedSubmoduleProjectivity`.** Over the field of
rationals $K = \mathbb{Q}$ and the cyclic group
$G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ of order $2$, Maschke's theorem implies
$\mathrm{cd}_{\mathbb{Q}}(G) = 0$, so every representation in `Rep ℚ (Multiplicative (ZMod 2))` is
projective and `Rep.HasBoundedSubmoduleProjectivity ℚ G n` holds for every $n$. -/
theorem exists_nontrivial_hasBoundedSubmoduleProjectivity (n : ℕ) :
    ∃ (K G : Type) (_ : Field K) (_ : Group G) (_ : Nontrivial G),
      HasBoundedSubmoduleProjectivity K G n := by
  have hGnt : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)⟩⟩
  refine ⟨ℚ, Multiplicative (ZMod 2), inferInstance, inferInstance, hGnt, ?_⟩
  rw [hasBoundedSubmoduleProjectivity_of_field_iff]
  intro ι κ _ α
  refine ⟨fun {E X} f e _ ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property e.hom.toLinearMap
    (LinearMap.id : X.V →ₗ[ℚ] X.V) ((Rep.epi_iff_surjective e).mp inferInstance)
  let sAvg : X ⟶ E :=
    Rep.ofHom
      { toLinearMap :=
          (2⁻¹ : ℚ) • ∑ g : Multiplicative (ZMod 2), (E.ρ g).comp (s₀.comp (X.ρ g⁻¹))
        isIntertwining' h := LinearMap.ext fun x ↦ by
          simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
            map_sum]
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
          change (E.ρ g) (s₀ ((X.ρ g⁻¹) ((X.ρ h) x))) =
            (E.ρ h) ((E.ρ (h⁻¹ * g)) (s₀ ((X.ρ (h⁻¹ * g)⁻¹) x)))
          have hE := LinearMap.congr_fun (map_mul E.ρ h (h⁻¹ * g)) (s₀ ((X.ρ (h⁻¹ * g)⁻¹) x))
          have hX := LinearMap.congr_fun (map_mul X.ρ g⁻¹ h) x
          simp only [mul_apply_eq_comp, mul_inv_cancel_left, mul_inv_rev, inv_inv] at hE hX ⊢
          rw [← hE, hX] }
  refine ⟨f ≫ sAvg, ?_⟩
  rw [Category.assoc]
  suffices hsAvg : sAvg ≫ e = 𝟙 X by rw [hsAvg, Category.comp_id]
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  have hsec : ∀ z : X.V, e.hom.toLinearMap (s₀ z) = z := fun z ↦ LinearMap.congr_fun hs₀ z
  have hsum : ∀ g : Multiplicative (ZMod 2),
      e.hom.toLinearMap ((E.ρ g) (s₀ ((X.ρ g⁻¹) x))) = x := fun g ↦ by
    have hint := LinearMap.congr_fun (e.hom.isIntertwining' g) (s₀ ((X.ρ g⁻¹) x))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hint
    rw [hint, hsec]
    have hmul := LinearMap.congr_fun (map_mul X.ρ g g⁻¹) x
    rw [mul_inv_cancel, map_one, one_apply_eq_self] at hmul
    exact hmul.symm
  change e.hom.toLinearMap
    ((2⁻¹ : ℚ) • ∑ g : Multiplicative (ZMod 2), (E.ρ g) (s₀ ((X.ρ g⁻¹) x))) = x
  rw [map_smul, map_sum]
  simp only [hsum, Finset.sum_const, Finset.card_univ]
  have hfintype : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  rw [hfintype, two_nsmul, ← two_smul ℚ x, smul_smul]
  norm_num

/-- **Negative `[Nontrivial]` witness refuting `Rep.HasBoundedSubmoduleProjectivity`.** Over the
field $K = \mathbb{Z}/2\mathbb{Z}$ and the cyclic group
$G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ of order $2$,
`Rep.HasBoundedSubmoduleProjectivity (ZMod 2) (Multiplicative (ZMod 2)) 1` is false: the
$1$-generated norm endomorphism $1 + g_0$ has image isomorphic to the trivial representation,
which is not projective since $\mathrm{cd}_{\mathbb{Z}/2\mathbb{Z}}(G) = \top$. -/
theorem exists_nontrivial_not_hasBoundedSubmoduleProjectivity :
    ∃ (K G : Type) (_ : Field K) (_ : Group G) (_ : Nontrivial G),
      ¬ HasBoundedSubmoduleProjectivity K G 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hGnt : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)⟩⟩
  refine ⟨ZMod 2, Multiplicative (ZMod 2), inferInstance, inferInstance, hGnt, fun hprop ↦ ?_⟩
  let G₂ := Multiplicative (ZMod 2)
  let T₂ := Rep.trivial (ZMod 2) G₂ (ZMod 2)
  let F₂ := Rep.free (ZMod 2) G₂ Unit
  let g₀ : G₂ := Multiplicative.ofAdd 1
  let v₀ : F₂.V := Finsupp.single () (MonoidAlgebra.single 1 1 + MonoidAlgebra.single g₀ 1)
  let α : F₂ ⟶ F₂ := Rep.freeLift (ZMod 2) G₂ F₂ fun _ ↦ v₀
  have : Projective (Limits.image α) :=
    (hasBoundedSubmoduleProjectivity_of_field_iff (K := ZMod 2) (G := G₂)).mp hprop Unit Unit
      (by simp) α
  have hg₀_sq : g₀ * g₀ = 1 := Multiplicative.toAdd.injective (show (1 : ZMod 2) + 1 = 0 from rfl)
  have hzmod2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hv₀_fix : ∀ γ : G₂, F₂.ρ γ v₀ = v₀ := fun γ ↦ by
    rcases hzmod2 γ.toAdd with h0 | h1
    · have hγ : γ = 1 := Multiplicative.toAdd.injective h0
      rw [hγ]; simp
    · have hγ : γ = g₀ := Multiplicative.toAdd.injective h1
      rw [hγ]
      have hv₀_split : v₀ =
          Finsupp.single () (MonoidAlgebra.single (1 : G₂) (1 : ZMod 2)) +
          Finsupp.single () (MonoidAlgebra.single g₀ (1 : ZMod 2)) := by
        simp [v₀, Finsupp.single_add]
      rw [hv₀_split]
      change (Representation.free (ZMod 2) G₂ Unit g₀)
        (Finsupp.single () (MonoidAlgebra.single 1 1) +
          Finsupp.single () (MonoidAlgebra.single g₀ 1)) =
        Finsupp.single () (MonoidAlgebra.single 1 1) +
          Finsupp.single () (MonoidAlgebra.single g₀ 1)
      rw [map_add, Representation.free_single_single, Representation.free_single_single,
        mul_one, hg₀_sq, add_comm]
  let toImg : T₂ ⟶ F₂ :=
    Rep.ofHom
      { toLinearMap := LinearMap.toSpanSingleton (ZMod 2) F₂.V v₀
        isIntertwining' γ := LinearMap.ext fun c ↦ by
          have hfix : (Representation.free (ZMod 2) G₂ Unit γ) v₀ = v₀ := hv₀_fix γ
          simp [LinearMap.toSpanSingleton_apply, map_smul, hfix] }
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : Unit →₀ (ZMod 2)[G₂] ↦ (f ()).coeff 1) h0
    have hne : g₀ ≠ 1 := fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)
    simp [v₀, hne.symm] at hc
  have htoImg_mono : Mono toImg := (Rep.mono_iff_injective toImg).mpr fun c₁ c₂ hc ↦ by
    have h1 : c₁ • v₀ = c₂ • v₀ := hc
    have hsub : (c₁ - c₂) • v₀ = 0 := by rwa [sub_smul, sub_eq_zero]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne)
  let eFac : F₂ ⟶ T₂ := Rep.freeLift (ZMod 2) G₂ T₂ fun _ ↦ (1 : ZMod 2)
  have heFac_epi : Epi eFac := (Rep.epi_iff_surjective eFac).mpr fun c ↦
    ⟨c • Finsupp.single () (MonoidAlgebra.single 1 1), by simp [eFac, F₂, T₂]⟩
  have hfac : eFac ≫ toImg = α := by
    apply Rep.free_ext
    intro u; cases u; simp [eFac, toImg, α, v₀, F₂, T₂]
  let mf : Limits.StrongEpiMonoFactorisation α :=
    { I := T₂, m := toImg, m_mono := htoImg_mono, e := eFac,
      e_strong_epi := strongEpi_of_epi eFac, fac := hfac }
  let isoTriv : Limits.image α ≅ T₂ :=
    Limits.IsImage.isoExt (Limits.Image.isImage α) mf.toMonoIsImage
  have : Projective T₂ := Projective.of_iso isoTriv inferInstance
  let P0 : ProjectiveResolution T₂ := ProjectiveResolution.self T₂
  have hP2 : Limits.IsZero (P0.complex.X 2) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 T₂ 2 (by decide)
  have hz2 : Limits.IsZero ((P0.complex.linearYonedaObj (ZMod 2) T₂).X 2) :=
    @ModuleCat.isZero_of_subsingleton (ZMod 2) _ _ ⟨hP2.eq_of_src⟩
  have hH2 : Limits.IsZero (groupCohomology T₂ 2) :=
    (Limits.IsZero.of_epi ((P0.complex.linearYonedaObj (ZMod 2) T₂).homologyπ 2)
      (Limits.IsZero.of_mono ((P0.complex.linearYonedaObj (ZMod 2) T₂).iCycles 2) hz2)).of_iso
      (groupCohomologyIso T₂ 2 P0)
  have hcyc : IsCyclic G₂ := ⟨⟨g₀, fun x ↦ by
    rcases hzmod2 x.toAdd with h0 | h1
    · exact ⟨0, Multiplicative.toAdd.injective h0.symm⟩
    · exact ⟨1, Multiplicative.toAdd.injective (by simpa [g₀] using h1.symm)⟩⟩⟩
  have hnotUnit : ¬ IsUnit (Nat.card G₂ : ZMod 2) := by
    have hc : Nat.card G₂ = 2 := by simp [G₂]
    rw [hc, CharP.cast_eq_zero (ZMod 2) 2]
    exact not_isUnit_zero
  exact not_isZero_groupCohomology_trivial_even_of_not_isUnit_natCard
    (k := ZMod 2) (C := G₂) hnotUnit 1 hH2

end Rep

end
