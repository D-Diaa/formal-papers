module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbBaseChange

import PaperLib.AlgebraicGeometry.Grassmannian.AffineChart
import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Open Chart Locus on `Gr(m + 1, H⁰(ℙ^N, O(m + 1)))`

This module constructs the open subscheme `grassProjOpenLocus k N m` of
`Gr(m + 1, H⁰(ℙ^N_k, O(m + 1)))` cut out chartwise by the non-vanishing of the universal
transition determinant `grassProjUnivDet` parameterizing tuples of the form `b_j * L` with
`L ∈ 𝒜_k 1` and `b_j ∈ 𝒜_k m`.

Over any infinite field extension `K / k`, the preimage of `grassProjOpenLocus k N m` along
`grassProjBaseChangeHom k K N m` is precisely the union of the standard Grassmannian charts
`chartι K (b * L)` (`preimage_grassProjOpenLocus`).

## Main declarations

* `TauCeti.AlgebraicGeometry.mem_range_chartι_iff_transitionDet_notMem`
* `TauCeti.AlgebraicGeometry.mem_chart_of_toSchemeHom_mem_range_chartι`
* `TauCeti.AlgebraicGeometry.grassProjOpenLocus`
* `TauCeti.AlgebraicGeometry.preimage_grassProjOpenLocus`
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousLocalization
open Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Polynomial non-vanishing and Grassmannian chart membership -/

section ChartPreliminaries

/-- A nonzero multivariate polynomial over a field extension `E / K` of an infinite field `K`
takes a nonzero value at some point with coordinates in `K`. -/
private lemma exists_eval_ne_zero_of_ne_zero {K E : Type*} [Field K] [Infinite K]
    [Field E] [Algebra K E] {ι : Type*} {P : MvPolynomial ι E} (hP : P ≠ 0) :
    ∃ v : ι → K, MvPolynomial.eval (fun i ↦ algebraMap K E (v i)) P ≠ 0 := by
  by_contra h
  push Not at h
  apply hP
  refine MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap K E))
    (fun _ ↦ (Set.infinite_univ.image (algebraMap K E).injective.injOn).mono
      (by rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩)) fun f hf ↦ ?_
  have hf' : ∀ i, ∃ a : K, algebraMap K E a = f i := fun i ↦ hf i trivial
  choose v hv using hf'
  rw [show f = fun i ↦ algebraMap K E (v i) from funext fun i ↦ (hv i).symm, map_zero]
  exact h v

/-- A point `chartι R x p` of the standard Grassmannian chart at `x` lies in the chart at `y`
if and only if `transitionDet R x y ∉ p.asIdeal`. -/
theorem mem_range_chartι_iff_transitionDet_notMem {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {k : ℕ} (x y : Fin k → M)
    (p : Spec (.of (ChartAlgebra R x))) :
    chartι R x p ∈ Set.range (chartι R y) ↔ ChartAlgebra.transitionDet R x y ∉ p.asIdeal := by
  have hloc : Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y)))) =
      (PrimeSpectrum.basicOpen (ChartAlgebra.transitionDet R x y) :
        Set (PrimeSpectrum (ChartAlgebra R x))) :=
    PrimeSpectrum.localization_away_comap_range (OverlapAlgebra R x y)
      (ChartAlgebra.transitionDet R x y)
  change _ ↔ p ∈ (PrimeSpectrum.basicOpen (ChartAlgebra.transitionDet R x y) :
    Set (PrimeSpectrum (ChartAlgebra R x)))
  rw [← hloc]
  constructor
  · rintro ⟨q, hq⟩
    have hpb := isPullback_chartι (R := R) x y
    obtain ⟨z, hzl, -⟩ := Scheme.Pullback.exists_preimage_pullback p q hq.symm
    have hfst : hpb.isoPullback.inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) =
        pullback.fst (chartι R x) (chartι R y) := by
      rw [Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_fst.symm
    refine ⟨hpb.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hfst]
    exact hzl
  · rintro ⟨w, rfl⟩
    refine ⟨(Spec.map (CommRingCat.ofHom
        (transitionAlgEquiv R x y : OverlapAlgebra R y x →+* OverlapAlgebra R x y)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) w, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, transition_chartι]

/-- Over a field extension `E / K`, a Grassmannian point `N : G(k, E ⊗[K] M; E)` lies in
`chart E (1 ⊗ₜ z)` whenever its classifying point `toSchemeHom N pt` lies in
`Set.range (chartι K z)`. -/
theorem mem_chart_of_toSchemeHom_mem_range_chartι {K E M : Type u} [Field K] [Field E]
    [Algebra K E] [AddCommGroup M] [Module K M] {k : ℕ}
    (N : G(k, E ⊗[K] M; E)) (z : Fin k → M) (pt : Spec (.of E))
    (hmem : toSchemeHom N pt ∈ Set.range (chartι K z)) :
    N ∈ chart E (fun i ↦ (1 : E) ⊗ₜ[K] z i) := by
  have htop := iSup_chartLocus_tmul_eq_top N
  have hne : ∃ w : Fin k → M, chartLocus N (fun i ↦ (1 : E) ⊗ₜ[K] w i) ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have hbot : (⨆ w : Fin k → M, chartLocus N (fun i ↦ (1 : E) ⊗ₜ[K] w i)) = ⊥ :=
      iSup_eq_bot.mpr hall
    rw [hbot] at htop
    exact bot_ne_top htop
  obtain ⟨w, hw_ne⟩ := hne
  have hw : N ∈ chart E (fun i ↦ (1 : E) ⊗ₜ[K] w i) :=
    chartLocus_eq_top_iff.mp ((Ideal.eq_bot_or_top _).resolve_left hw_ne)
  let g : ChartAlgebra K w →ₐ[K] E := (chartHomEquiv K w E).symm ⟨N, hw⟩
  have hto : toSchemeHom N = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ chartι K w := by
    have h1 := toSchemeHom_chartHomEquiv w g
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  rw [hto, Scheme.Hom.comp_apply, mem_range_chartι_iff_transitionDet_notMem] at hmem
  have hne0 : g (ChartAlgebra.transitionDet K w z) ≠ 0 := fun h0 ↦ hmem <| by
    change g (ChartAlgebra.transitionDet K w z) ∈ pt.asIdeal
    rw [h0]; exact Submodule.zero_mem _
  have hN_eq : N = (chartHomEquiv K w E g).1 := by
    change N = ((chartHomEquiv K w E) ((chartHomEquiv K w E).symm ⟨N, hw⟩)).1
    rw [Equiv.apply_symm_apply]
  rw [hN_eq, chartHomEquiv_mem_chart_iff]
  exact isUnit_iff_ne_zero.mpr hne0

end ChartPreliminaries

/-! ### 2. The open locus on `Gr(m + 1, H⁰(ℙ^N, O(m + 1)))` and its base change -/

section OpenLocus

/-- The index type for the polynomial variables parameterizing `(L, b)` with `L ∈ 𝒜_k 1` and
`b : Fin (m + 1) → 𝒜_k m`. -/
private abbrev GrassProjVarIdx (k : Type u) [Field k] (N m : ℕ) : Type :=
  Fin (Module.finrank k (ProjHomog k N 1)) ⊕
    (Fin (m + 1) × Fin (Module.finrank k (ProjHomog k N m)))

/-- Universal `(m + 1) × (m + 1)` transition matrix from the chart at `x` to a variable tuple
`b_j * L`, with entries in `MvPolynomial (GrassProjVarIdx k N m) (ChartAlgebra k x)`. -/
private noncomputable def grassProjUnivMatrix (k : Type u) [Field k] (N m : ℕ)
    (x : Fin (m + 1) → ProjHomog k N (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1))
      (MvPolynomial (GrassProjVarIdx k N m) (ChartAlgebra k x)) :=
  let B₁ := Module.finBasis k (ProjHomog k N 1)
  let B_m := Module.finBasis k (ProjHomog k N m)
  Matrix.of fun i j ↦
    ∑ c, ∑ a,
      MvPolynomial.C (ChartAlgebra.universalLinearMap k x
        ⟨(B_m c).1 * (B₁ a).1, mul_mem_projHomog (B_m c).2 (B₁ a).2⟩ i) *
        MvPolynomial.X (Sum.inr (j, c)) * MvPolynomial.X (Sum.inl a)

/-- Determinant of the universal transition matrix `grassProjUnivMatrix k N m x`. -/
private noncomputable def grassProjUnivDet (k : Type u) [Field k] (N m : ℕ)
    (x : Fin (m + 1) → ProjHomog k N (m + 1)) :
    MvPolynomial (GrassProjVarIdx k N m) (ChartAlgebra k x) :=
  (grassProjUnivMatrix k N m x).det

/-- The open subset of the chart `Spec (ChartAlgebra k x)` where `grassProjUnivDet k N m x`
is not identically zero. -/
private noncomputable def grassProjChartOpen (k : Type u) [Field k] (N m : ℕ)
    (x : Fin (m + 1) → ProjHomog k N (m + 1)) :
    (Spec (.of (ChartAlgebra k x))).Opens :=
  ⨆ d : GrassProjVarIdx k N m →₀ ℕ,
    (PrimeSpectrum.basicOpen ((grassProjUnivDet k N m x).coeff d) :
      (Spec (.of (ChartAlgebra k x))).Opens)

private lemma mem_grassProjChartOpen_iff {k : Type u} [Field k] {N m : ℕ}
    {x : Fin (m + 1) → ProjHomog k N (m + 1)} {p : Spec (.of (ChartAlgebra k x))} :
    p ∈ grassProjChartOpen k N m x ↔
      ∃ d : GrassProjVarIdx k N m →₀ ℕ, (grassProjUnivDet k N m x).coeff d ∉ p.asIdeal :=
  TopologicalSpace.Opens.mem_iSup

/-- The open locus in `Gr(m + 1, H⁰(ℙ^N_k, O(m + 1)))` cut out chartwise by non-vanishing of
`grassProjUnivDet`. Over any infinite extension `K / k`, its preimage is the union of the charts
`chartι K (b * L)` (`preimage_grassProjOpenLocus`). -/
noncomputable def grassProjOpenLocus (k : Type u) [Field k] (N m : ℕ) :
    (Module.Grassmannian.scheme k (ProjHomog k N (m + 1)) (m + 1)).Opens :=
  ⨆ x : Fin (m + 1) → ProjHomog k N (m + 1), chartι k x ''ᵁ grassProjChartOpen k N m x

/-- Chart-level base-change `K`-algebra equivalence
`K ⊗[k] ChartAlgebra k x ≃ₐ[K] ChartAlgebra K x_K`. -/
private noncomputable def grassProjChartBaseChangeEquiv (k K : Type u) [Field k] [Field K]
    [Algebra k K] (N m : ℕ) (x : Fin (m + 1) → ProjHomog k N (m + 1)) :
    K ⊗[k] ChartAlgebra k x ≃ₐ[K]
      ChartAlgebra K (fun i ↦ projHomogBaseChangeEquiv k K N (m + 1) ((1 : K) ⊗ₜ[k] x i)) :=
  (ChartAlgebra.baseChangeAlgEquiv k K x).trans
    (ChartAlgebra.congrAlgEquiv (projHomogBaseChangeEquiv k K N (m + 1))
      (fun j ↦ (1 : K) ⊗ₜ[k] x j))

/-- Chart-level base-change ring homomorphism `ChartAlgebra k x →+* ChartAlgebra K x_K`
intertwining `chartι K x_K ≫ grassProjBaseChangeHom k K N m` with `chartι k x`. -/
private noncomputable def grassProjChartBaseChange (k K : Type u) [Field k] [Field K]
    [Algebra k K] (N m : ℕ) (x : Fin (m + 1) → ProjHomog k N (m + 1)) :
    ChartAlgebra k x →+*
      ChartAlgebra K (fun i ↦ projHomogBaseChangeEquiv k K N (m + 1) ((1 : K) ⊗ₜ[k] x i)) :=
  ((grassProjChartBaseChangeEquiv k K N m x).toAlgHom.restrictScalars k).comp
    Algebra.TensorProduct.includeRight

private lemma grassProjChartBaseChange_apply_universalLinearMap (k K : Type u) [Field k] [Field K]
    [Algebra k K] (N m : ℕ) (x : Fin (m + 1) → ProjHomog k N (m + 1))
    (P : ProjHomog k N (m + 1)) (i : Fin (m + 1)) :
    grassProjChartBaseChange k K N m x (ChartAlgebra.universalLinearMap k x P i) =
      ChartAlgebra.universalLinearMap K
        (fun j ↦ projHomogBaseChangeEquiv k K N (m + 1) ((1 : K) ⊗ₜ[k] x j))
        (projHomogBaseChangeEquiv k K N (m + 1) ((1 : K) ⊗ₜ[k] P)) i := by
  change (ChartAlgebra.congrAlgEquiv (projHomogBaseChangeEquiv k K N (m + 1))
      (fun j ↦ (1 : K) ⊗ₜ[k] x j))
    (ChartAlgebra.baseChangeAlgEquiv k K x
      ((1 : K) ⊗ₜ[k] ChartAlgebra.universalLinearMap k x P i)) = _
  rw [ChartAlgebra.baseChangeAlgEquiv_tmul_universalLinearMap, one_smul]
  exact ChartAlgebra.congrAlgEquiv_universalLinearMap (projHomogBaseChangeEquiv k K N (m + 1))
    (fun j ↦ (1 : K) ⊗ₜ[k] x j) ((1 : K) ⊗ₜ[k] P) i

/-- The chart base-change morphism `Spec.map (grassProjChartBaseChange k K N m x)` forms a
pullback square with `chartι K x_K`, `chartι k x`, and `grassProjBaseChangeHom k K N m`. -/
private lemma isPullback_chartι_grassProjBaseChangeHom (k K : Type u) [Field k] [Field K]
    [Algebra k K] (N m : ℕ) (x : Fin (m + 1) → ProjHomog k N (m + 1)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (grassProjChartBaseChange k K N m x)))
      (chartι K (fun i ↦ projHomogBaseChangeEquiv k K N (m + 1) ((1 : K) ⊗ₜ[k] x i)))
      (chartι k x)
      (grassProjBaseChangeHom k K N m) := by
  let e := projHomogBaseChangeEquiv k K N (m + 1)
  let y : Fin (m + 1) → K ⊗[k] ProjHomog k N (m + 1) := fun i ↦ (1 : K) ⊗ₜ[k] x i
  let x_K : Fin (m + 1) → ProjHomog K N (m + 1) := e ∘ y
  let e_alg := grassProjChartBaseChangeEquiv k K N m x
  have hsq : Spec.map (CommRingCat.ofHom (grassProjChartBaseChange k K N m x)) ≫ chartι k x =
      chartι K x_K ≫ grassProjBaseChangeHom k K N m := by
    rw [grassProjBaseChangeHom_def]
    have hcongr := chartι_schemeCongrHom e y
    have hcongr_inv : chartι K x_K ≫ (schemeCongr (m + 1) e).inv =
        Spec.map (CommRingCat.ofHom (ChartAlgebra.congrAlgEquiv e y).toRingHom) ≫
          chartι K y := by
      rw [Iso.comp_inv_eq, Category.assoc, schemeCongr_hom, hcongr, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hid : (ChartAlgebra.congrAlgEquiv e y).toRingHom.comp
          (ChartAlgebra.congrAlgEquiv e y).symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun z ↦ (ChartAlgebra.congrAlgEquiv e y).apply_symm_apply z
      change chartι K x_K = Spec.map (CommRingCat.ofHom
        ((ChartAlgebra.congrAlgEquiv e y).toRingHom.comp
          (ChartAlgebra.congrAlgEquiv e y).symm.toRingHom)) ≫ chartι K x_K
      rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    rw [← Category.assoc, hcongr_inv, Category.assoc, chartι_tmul_baseChangeProj, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have hpb_outer : IsPullback
      (Spec.map (CommRingCat.ofHom (grassProjChartBaseChange k K N m x)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (ChartAlgebra K x_K))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlgebra k x))))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    let e_pb := pullbackSpecIso k (ChartAlgebra k x) K
    let e_ring : ChartAlgebra K x_K ≃+* ChartAlgebra k x ⊗[k] K :=
      e_alg.symm.toRingEquiv.trans (Algebra.TensorProduct.comm k K (ChartAlgebra k x)).toRingEquiv
    let e_spec : Spec (.of (ChartAlgebra K x_K)) ≅ Spec (.of (ChartAlgebra k x ⊗[k] K)) :=
      Scheme.Spec.mapIso e_ring.symm.toCommRingCatIso.op
    have hpb0 : IsPullback
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlgebra k x))))
          (Spec.map (CommRingCat.ofHom (algebraMap k K))))
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlgebra k x))))
          (Spec.map (CommRingCat.ofHom (algebraMap k K))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (ChartAlgebra k x))))
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
      IsPullback.of_hasPullback _ _
    refine IsPullback.of_iso hpb0 (e_pb ≪≫ e_spec.symm) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id, Iso.trans_hom, Category.assoc,
        ← Iso.inv_comp_eq (α := e_pb), pullbackSpecIso_inv_fst]
      change Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        Spec.map (CommRingCat.ofHom e_ring.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (grassProjChartBaseChange k K N m x))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun a ↦ ?_
      change a ⊗ₜ[k] 1 = e_ring (grassProjChartBaseChange k K N m x a)
      simp [grassProjChartBaseChange, e_ring, e_alg]
    · rw [Iso.refl_hom, Category.comp_id, Iso.trans_hom, Category.assoc,
        ← Iso.inv_comp_eq (α := e_pb), pullbackSpecIso_inv_snd]
      change Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := k) (A := ChartAlgebra k x)
            (B := K)).toRingHom) =
        Spec.map (CommRingCat.ofHom e_ring.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (ChartAlgebra K x_K)))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun r ↦ ?_
      change 1 ⊗ₜ[k] r = e_ring (algebraMap K (ChartAlgebra K x_K) r)
      simp [e_ring, e_alg, Algebra.TensorProduct.algebraMap_apply]
  have hpb_right := isPullback_grassProjBaseChangeHom k K N m
  have houter' : IsPullback
      (Spec.map (CommRingCat.ofHom (grassProjChartBaseChange k K N m x)))
      (chartι K x_K ≫ toSpec K (ProjHomog K N (m + 1)) (m + 1))
      (chartι k x ≫ toSpec k (ProjHomog k N (m + 1)) (m + 1))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    simpa only [chartι_toSpec] using hpb_outer
  exact IsPullback.of_bot houter' hsq hpb_right

/-- Evaluation identity: evaluating `MvPolynomial.map (ψ ∘ θ_x) (grassProjUnivDet k N m x)` at a
coordinate vector `v : GrassProjVarIdx k N m → K` yields `ψ (transitionDet K x_K z)` for the
corresponding tuple `z_j = b_j * L`. -/
private lemma eval_map_grassProjUnivDet {k K E : Type u} [Field k] [Field K] [Algebra k K]
    [Field E] [Algebra K E] {N m : ℕ}
    (x : Fin (m + 1) → ProjHomog k N (m + 1))
    (ψ : ChartAlgebra K (fun i ↦ projHomogBaseChangeEquiv k K N (m + 1) ((1 : K) ⊗ₜ[k] x i)) →ₐ[K]
      E)
    (v : GrassProjVarIdx k N m → K) :
    let B₁ := Module.finBasis k (ProjHomog k N 1)
    let B_m := Module.finBasis k (ProjHomog k N m)
    let e₁ := projHomogBaseChangeEquiv k K N 1
    let e_m := projHomogBaseChangeEquiv k K N m
    let L : ProjHomog K N 1 := ∑ a, v (Sum.inl a) • e₁ ((1 : K) ⊗ₜ[k] B₁ a)
    let b : Fin (m + 1) → ProjHomog K N m :=
      fun j ↦ ∑ c, v (Sum.inr (j, c)) • e_m ((1 : K) ⊗ₜ[k] B_m c)
    let z : Fin (m + 1) → ProjHomog K N (m + 1) :=
      fun j ↦ ⟨(b j).1 * L.1, mul_mem_projHomog (b j).2 L.2⟩
    MvPolynomial.eval (fun t ↦ algebraMap K E (v t))
        (MvPolynomial.map (ψ.toRingHom.comp (grassProjChartBaseChange k K N m x))
          (grassProjUnivDet k N m x)) =
      ψ (ChartAlgebra.transitionDet K
        (fun i ↦ projHomogBaseChangeEquiv k K N (m + 1) ((1 : K) ⊗ₜ[k] x i)) z) := by
  intro B₁ B_m e₁ e_m L b z
  let e_mp := projHomogBaseChangeEquiv k K N (m + 1)
  let x_K : Fin (m + 1) → ProjHomog K N (m + 1) := fun i ↦ e_mp ((1 : K) ⊗ₜ[k] x i)
  let θ := grassProjChartBaseChange k K N m x
  let ev : MvPolynomial (GrassProjVarIdx k N m) (ChartAlgebra k x) →+* E :=
    (MvPolynomial.eval (fun t ↦ algebraMap K E (v t))).comp
      (MvPolynomial.map (ψ.toRingHom.comp θ))
  rw [grassProjUnivDet, ChartAlgebra.transitionDet_def]
  change ev (grassProjUnivMatrix k N m x).det = ψ (ChartAlgebra.transitionMatrix K x_K z).det
  rw [RingHom.map_det, AlgHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
    grassProjUnivMatrix, Matrix.of_apply, ChartAlgebra.transitionMatrix_apply]
  have hz_eq : z j = ∑ c, ∑ a,
      (v (Sum.inr (j, c)) * v (Sum.inl a)) •
        e_mp ((1 : K) ⊗ₜ[k] ⟨(B_m c).1 * (B₁ a).1, mul_mem_projHomog (B_m c).2 (B₁ a).2⟩) := by
    rw [← SetLike.coe_eq_coe]
    have hmul : ∀ c a, (e_m ((1 : K) ⊗ₜ[k] B_m c) : MvPolynomial (Fin (N + 1)) K) *
        (e₁ ((1 : K) ⊗ₜ[k] B₁ a) : MvPolynomial (Fin (N + 1)) K) =
        (e_mp ((1 : K) ⊗ₜ[k] ⟨(B_m c).1 * (B₁ a).1,
          mul_mem_projHomog (B_m c).2 (B₁ a).2⟩) : MvPolynomial (Fin (N + 1)) K) := by
      intro c a
      simp only [e_m, e₁, e_mp, projHomogBaseChangeEquiv_tmul, map_mul, map_one, one_mul]
    calc (z j : MvPolynomial (Fin (N + 1)) K)
        = (∑ c, v (Sum.inr (j, c)) • (e_m ((1 : K) ⊗ₜ[k] B_m c) : MvPolynomial (Fin (N + 1)) K)) *
            (∑ a, v (Sum.inl a) • (e₁ ((1 : K) ⊗ₜ[k] B₁ a) : MvPolynomial (Fin (N + 1)) K)) := by
          change (b j : MvPolynomial (Fin (N + 1)) K) * (L : MvPolynomial (Fin (N + 1)) K) = _
          simp only [b, L, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      _ = ∑ c, ∑ a, (v (Sum.inr (j, c)) * v (Sum.inl a)) •
            ((e_m ((1 : K) ⊗ₜ[k] B_m c) : MvPolynomial (Fin (N + 1)) K) *
              (e₁ ((1 : K) ⊗ₜ[k] B₁ a) : MvPolynomial (Fin (N + 1)) K)) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, smul_mul_smul_comm]
      _ = ∑ c, ∑ a, (v (Sum.inr (j, c)) * v (Sum.inl a)) •
            (e_mp ((1 : K) ⊗ₜ[k] ⟨(B_m c).1 * (B₁ a).1,
              mul_mem_projHomog (B_m c).2 (B₁ a).2⟩) : MvPolynomial (Fin (N + 1)) K) := by
          simp_rw [hmul]
      _ = _ := by
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
  rw [hz_eq]
  simp only [ev, θ, RingHom.comp_apply, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    grassProjChartBaseChange_apply_universalLinearMap, Finset.sum_apply, map_smul,
    Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ψ.commutes, ψ.commutes]
  ring

/-- Forward inclusion of `preimage_grassProjOpenLocus`. -/
private lemma preimage_grassProjOpenLocus_le (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Infinite K] (N m : ℕ) :
    grassProjBaseChangeHom k K N m ⁻¹ᵁ grassProjOpenLocus k N m ≤
      ⨆ p : ProjHomog K N 1 × (Fin (m + 1) → ProjHomog K N m),
        (chartι K (fun i ↦ ⟨(p.2 i).1 * p.1.1, mul_mem_projHomog (p.2 i).2 p.1.2⟩)).opensRange := by
  intro w hw
  let π_G := grassProjBaseChangeHom k K N m
  let B₁ := Module.finBasis k (ProjHomog k N 1)
  let B_m := Module.finBasis k (ProjHomog k N m)
  let e₁ := projHomogBaseChangeEquiv k K N 1
  let e_m := projHomogBaseChangeEquiv k K N m
  let e_mp := projHomogBaseChangeEquiv k K N (m + 1)
  change π_G w ∈ grassProjOpenLocus k N m at hw
  rw [grassProjOpenLocus, TopologicalSpace.Opens.mem_iSup] at hw
  obtain ⟨x, p, hp, hxp⟩ := hw
  rw [SetLike.mem_coe, mem_grassProjChartOpen_iff] at hp
  obtain ⟨d, hd⟩ := hp
  let x_K : Fin (m + 1) → ProjHomog K N (m + 1) := fun i ↦ e_mp ((1 : K) ⊗ₜ[k] x i)
  let θ := grassProjChartBaseChange k K N m x
  have hpb := isPullback_chartι_grassProjBaseChangeHom k K N m x
  obtain ⟨z, hzl, hzr⟩ := Scheme.Pullback.exists_preimage_pullback p w hxp
  let q : Spec (.of (ChartAlgebra K x_K)) := hpb.isoPullback.inv z
  have hq_fst : Spec.map (CommRingCat.ofHom θ) q = p := by
    have hfst : hpb.isoPullback.inv ≫ Spec.map (CommRingCat.ofHom θ) =
        pullback.fst (chartι k x) π_G := by
      rw [Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_fst.symm
    rw [← Scheme.Hom.comp_apply, hfst]
    exact hzl
  have hq_snd : chartι K x_K q = w := by
    have hsnd : hpb.isoPullback.inv ≫ chartι K x_K = pullback.snd (chartι k x) π_G := by
      rw [Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_snd.symm
    rw [← Scheme.Hom.comp_apply, hsnd]
    exact hzr
  let A_K := ChartAlgebra K x_K
  have : q.asIdeal.IsPrime := q.isPrime
  let E := FractionRing (A_K ⧸ q.asIdeal)
  let ψ : A_K →ₐ[K] E :=
    (IsScalarTower.toAlgHom K (A_K ⧸ q.asIdeal) E).comp (Ideal.Quotient.mkₐ K q.asIdeal)
  have hker_ψ : RingHom.ker ψ.toRingHom = q.asIdeal := by
    ext a
    change algebraMap (A_K ⧸ q.asIdeal) E (Ideal.Quotient.mk q.asIdeal a) = 0 ↔ a ∈ q.asIdeal
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A_K ⧸ q.asIdeal) E),
      Ideal.Quotient.eq_zero_iff_mem]
  have hP_ne : MvPolynomial.map (ψ.toRingHom.comp θ) (grassProjUnivDet k N m x) ≠ 0 := by
    intro h0
    have hd0 : (MvPolynomial.map (ψ.toRingHom.comp θ)
        (grassProjUnivDet k N m x)).coeff d = 0 := by
      rw [h0]; rfl
    rw [MvPolynomial.coeff_map, RingHom.comp_apply] at hd0
    have hmem_q : θ ((grassProjUnivDet k N m x).coeff d) ∈ q.asIdeal := by
      rw [← hker_ψ]; exact hd0
    have hmem_p : (grassProjUnivDet k N m x).coeff d ∈ p.asIdeal := by
      rw [← hq_fst]; exact hmem_q
    exact hd hmem_p
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_of_ne_zero (K := K) (E := E) hP_ne
  rw [eval_map_grassProjUnivDet x ψ v] at hv
  let L : ProjHomog K N 1 := ∑ a, v (Sum.inl a) • e₁ ((1 : K) ⊗ₜ[k] B₁ a)
  let b : Fin (m + 1) → ProjHomog K N m :=
    fun j ↦ ∑ c, v (Sum.inr (j, c)) • e_m ((1 : K) ⊗ₜ[k] B_m c)
  let z_tuple : Fin (m + 1) → ProjHomog K N (m + 1) :=
    fun j ↦ ⟨(b j).1 * L.1, mul_mem_projHomog (b j).2 L.2⟩
  have hnot : ChartAlgebra.transitionDet K x_K z_tuple ∉ q.asIdeal := by
    rw [← hker_ψ]; exact hv
  have hw_mem : w ∈ Set.range (chartι K z_tuple) := by
    rw [← hq_snd, mem_range_chartι_iff_transitionDet_notMem]
    exact hnot
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨(L, b), hw_mem⟩

/-- Reverse inclusion of `preimage_grassProjOpenLocus`. -/
private lemma le_preimage_grassProjOpenLocus (k K : Type u) [Field k] [Field K] [Algebra k K]
    (N m : ℕ) :
    (⨆ p : ProjHomog K N 1 × (Fin (m + 1) → ProjHomog K N m),
        (chartι K (fun i ↦ ⟨(p.2 i).1 * p.1.1, mul_mem_projHomog (p.2 i).2 p.1.2⟩)).opensRange) ≤
      grassProjBaseChangeHom k K N m ⁻¹ᵁ grassProjOpenLocus k N m := by
  intro w hw
  rw [TopologicalSpace.Opens.mem_iSup] at hw
  obtain ⟨⟨L, b⟩, hw_z⟩ := hw
  let π_G := grassProjBaseChangeHom k K N m
  let B₁ := Module.finBasis k (ProjHomog k N 1)
  let B_m := Module.finBasis k (ProjHomog k N m)
  let e₁ := projHomogBaseChangeEquiv k K N 1
  let e_m := projHomogBaseChangeEquiv k K N m
  let e_mp := projHomogBaseChangeEquiv k K N (m + 1)
  let z_tuple : Fin (m + 1) → ProjHomog K N (m + 1) :=
    fun j ↦ ⟨(b j).1 * L.1, mul_mem_projHomog (b j).2 L.2⟩
  let B_mp := Module.finBasis k (ProjHomog k N (m + 1))
  let B_mp_K : Module.Basis (Fin (Module.finrank k (ProjHomog k N (m + 1)))) K
      (ProjHomog K N (m + 1)) :=
    (B_mp.baseChange K).map e_mp
  obtain ⟨σ, -, q, hqw⟩ := exists_injective_mem_range_chartι_basis B_mp_K w
  let x : Fin (m + 1) → ProjHomog k N (m + 1) := B_mp ∘ σ
  let x_K : Fin (m + 1) → ProjHomog K N (m + 1) := fun i ↦ e_mp ((1 : K) ⊗ₜ[k] x i)
  have hxK_eq : B_mp_K ∘ σ = x_K := funext fun i ↦ by
    simp [B_mp_K, x_K, x, Module.Basis.baseChange_apply]
  have hmem_xK : w ∈ Set.range (chartι K x_K) := by
    have hmem0 : w ∈ Set.range (chartι K (B_mp_K ∘ σ)) := ⟨q, hqw⟩
    rwa [hxK_eq] at hmem0
  obtain ⟨q', hq'w⟩ := hmem_xK
  have hnot : ChartAlgebra.transitionDet K x_K z_tuple ∉ q'.asIdeal := by
    rw [← mem_range_chartι_iff_transitionDet_notMem, hq'w]
    exact hw_z
  let B₁_K := (B₁.baseChange K).map e₁
  let B_m_K := (B_m.baseChange K).map e_m
  let v : GrassProjVarIdx k N m → K :=
    Sum.elim (fun a ↦ B₁_K.repr L a) (fun p ↦ B_m_K.repr (b p.1) p.2)
  have hL_eq : ∑ a, v (Sum.inl a) • e₁ ((1 : K) ⊗ₜ[k] B₁ a) = L := by
    simpa only [v, Sum.elim_inl, B₁_K, Module.Basis.map_apply,
      Module.Basis.baseChange_apply] using B₁_K.sum_repr L
  have hb_eq : ∀ j, ∑ c, v (Sum.inr (j, c)) • e_m ((1 : K) ⊗ₜ[k] B_m c) = b j := fun j ↦ by
    simpa only [v, Sum.elim_inr, B_m_K, Module.Basis.map_apply,
      Module.Basis.baseChange_apply] using B_m_K.sum_repr (b j)
  let A_K := ChartAlgebra K x_K
  have : q'.asIdeal.IsPrime := q'.isPrime
  let E := FractionRing (A_K ⧸ q'.asIdeal)
  let ψ : A_K →ₐ[K] E :=
    (IsScalarTower.toAlgHom K (A_K ⧸ q'.asIdeal) E).comp (Ideal.Quotient.mkₐ K q'.asIdeal)
  have hker_ψ : RingHom.ker ψ.toRingHom = q'.asIdeal := by
    ext a
    change algebraMap (A_K ⧸ q'.asIdeal) E (Ideal.Quotient.mk q'.asIdeal a) = 0 ↔ a ∈ q'.asIdeal
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A_K ⧸ q'.asIdeal) E),
      Ideal.Quotient.eq_zero_iff_mem]
  let θ := grassProjChartBaseChange k K N m x
  have heval := eval_map_grassProjUnivDet x ψ v
  dsimp only at heval
  have hz_match : (fun j ↦ (⟨(∑ c, v (Sum.inr (j, c)) • e_m ((1 : K) ⊗ₜ[k] B_m c)).1 *
        (∑ a, v (Sum.inl a) • e₁ ((1 : K) ⊗ₜ[k] B₁ a)).1,
      mul_mem_projHomog (Subtype.prop _) (Subtype.prop _)⟩ : ProjHomog K N (m + 1))) = z_tuple := by
    funext j; apply Subtype.ext; dsimp only [z_tuple]; rw [hL_eq, hb_eq j]
  rw [hz_match] at heval
  have hP_ne : MvPolynomial.map (ψ.toRingHom.comp θ) (grassProjUnivDet k N m x) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at heval
    apply hnot
    rw [← hker_ψ]
    exact heval.symm
  have hex_d : ∃ d, (grassProjUnivDet k N m x).coeff d ∉
      (Spec.map (CommRingCat.ofHom θ) q').asIdeal := by
    by_contra hall
    push Not at hall
    apply hP_ne
    ext d
    rw [MvPolynomial.coeff_map, RingHom.comp_apply]
    change ψ (θ ((grassProjUnivDet k N m x).coeff d)) = 0
    have hmem : θ ((grassProjUnivDet k N m x).coeff d) ∈ q'.asIdeal := hall d
    rw [← hker_ψ] at hmem
    exact hmem
  obtain ⟨d, hd⟩ := hex_d
  have hpb := isPullback_chartι_grassProjBaseChangeHom k K N m x
  change π_G w ∈ grassProjOpenLocus k N m
  rw [grassProjOpenLocus, TopologicalSpace.Opens.mem_iSup]
  refine ⟨x, Spec.map (CommRingCat.ofHom θ) q', ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_grassProjChartOpen_iff]
    exact ⟨d, hd⟩
  · change chartι k x (Spec.map (CommRingCat.ofHom θ) q') = π_G w
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply, hq'w]

/-- Over any infinite field extension `K / k`, the preimage of `grassProjOpenLocus k N m` along
`grassProjBaseChangeHom k K N m` is the union of the Grassmannian charts `chartι K (b * L)`. -/
theorem preimage_grassProjOpenLocus (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Infinite K] (N m : ℕ) :
    grassProjBaseChangeHom k K N m ⁻¹ᵁ grassProjOpenLocus k N m =
      ⨆ p : ProjHomog K N 1 × (Fin (m + 1) → ProjHomog K N m),
        (chartι K (fun i ↦ ⟨(p.2 i).1 * p.1.1, mul_mem_projHomog (p.2 i).2 p.1.2⟩)).opensRange :=
  le_antisymm (preimage_grassProjOpenLocus_le k K N m) (le_preimage_grassProjOpenLocus k K N m)

end OpenLocus

end TauCeti.AlgebraicGeometry
