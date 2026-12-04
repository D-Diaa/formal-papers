module

public import PaperLib.AlgebraicGeometry.FlagVariety.IncidenceScheme
public import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.RankOne
public import PaperLib.AlgebraicGeometry.Grassmannian.Plucker

-- Proof-only: unfold `chartι` to `(glueData R M k).ι` for `Multicoequalizer.π_desc`.
import all TauCeti.AlgebraicGeometry.Grassmannian.Basic

/-!
# The Global Relative Plücker Closed Immersion

For a commutative ring `R` and an `R`-module `M` (with no finiteness, freeness, or projectivity
hypotheses), this module glues `Module.Grassmannian.functorPlucker` into global Grassmannian,
projective-spectrum, and two-step incidence flag morphisms over `Spec (.of R)` and proves
unconditionally that each is a closed immersion:

1. **Plücker chart coordinate homomorphisms and Cramer surjectivity**:
   `ChartAlgebra.pluckerAlgHom x : ChartAlgebra R (wedgeSingleton x) →ₐ[R] ChartAlgebra R x`
   evaluates pure-wedge coordinates to universal transition determinants, satisfies Cramer's
   column-replacement identity (`ChartAlgebra.transitionDet_update`), and is surjective
   (`ChartAlgebra.pluckerAlgHom_surjective`).
2. **Glued global and projective Plücker morphisms and chart Cartesian squares**:
   `schemePluckerHom R M k` and `projPluckerHom R M k` glue the chart morphisms over `Spec (.of R)`,
   intertwine `toSchemeHom` with `functorPlucker`, and form Cartesian chart pullback squares
   (`isPullback_chartι_schemePluckerHom`).
3. **Unconditional Grassmannian and incidence-flag Plücker closed immersions**:
   covering each exterior singleton chart by pure-wedge basic opens establishes
   `isClosedImmersion_schemePluckerHom`, `isClosedImmersion_projPluckerHom`, and
   `isClosedImmersion_flagPluckerHom`, together with `ℤ`-witnesses for embedded flags and Plücker
   quadric non-surjectivity.

## Main declarations

* `Module.Grassmannian.ChartAlgebra.pluckerAlgHom`,
  `Module.Grassmannian.ChartAlgebra.pluckerAlgHom_universalLinearMap_ιMulti`,
  `Module.Grassmannian.ChartAlgebra.transitionDet_update`,
  `Module.Grassmannian.ChartAlgebra.pluckerAlgHom_surjective`,
  `Module.Grassmannian.isClosedImmersion_spec_pluckerAlgHom`.
* `Module.Grassmannian.schemePluckerHom`, `Module.Grassmannian.projPluckerHom`,
  `Module.Grassmannian.chartι_schemePluckerHom`, `Module.Grassmannian.schemePluckerHom_toSpec`,
  `Module.Grassmannian.toSchemeHom_schemePluckerHom`, `Module.Grassmannian.projPluckerHom_toSpec`,
  `Module.Grassmannian.isPullback_chartι_schemePluckerHom`.
* `Module.Grassmannian.isClosedImmersion_schemePluckerHom`,
  `Module.Grassmannian.isClosedImmersion_projPluckerHom`,
  `Module.Grassmannian.flagPluckerHom`, `Module.Grassmannian.isClosedImmersion_flagPluckerHom`.
* `Module.Grassmannian.exists_distinct_flagPluckerHom_fin_three_int`,
  `Module.Grassmannian.not_surjective_schemePluckerHom_fin_four_int_two`,
  `Module.Grassmannian.not_isIso_schemePluckerHom_fin_four_int_two`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

open PaperLib.Module.Grassmannian

/-! ### 1. Plücker Chart Coordinate Homomorphism and Cramer Surjectivity -/

section ChartPlucker

universe u v w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

/-- Chart pullback equivalence phrased with `wedgeSingleton`: for any commutative `R`-algebra
`A` and `N ∈ G(k, A ⊗[R] M; A)`, `functorPlucker N` lies in the singleton chart at
`1 ⊗ₜ wedgeSingleton x` if and only if `N` lies in the chart at `1 ⊗ₜ x`. -/
theorem functorPlucker_mem_chart_wedgeSingleton_tmul_iff {A : Type w} [CommRing A] [Algebra R A]
    {N : G(k, A ⊗[R] M; A)} {x : Fin k → M} :
    functorPlucker N ∈ chart A (fun i : Fin 1 ↦ (1 : A) ⊗ₜ[R] wedgeSingleton (A := R) x i) ↔
      N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) := by
  have h : (fun i : Fin 1 ↦ (1 : A) ⊗ₜ[R] wedgeSingleton (A := R) x i) =
      fun _ : Fin 1 ↦ (1 : A) ⊗ₜ[R] exteriorPower.ιMulti R k x := by
    ext i; rw [wedgeSingleton_apply]
  rw [h]
  exact functorPlucker_mem_chart_iff

namespace ChartAlgebra

/-- The **Plücker chart coordinate `R`-algebra homomorphism**
`ChartAlgebra R (wedgeSingleton x) →ₐ[R] ChartAlgebra R x`, classifying the functorial Plücker
point of the universal chart point `N₀ ∈ chart (ChartAlgebra R x) (1 ⊗ₜ x)`. -/
noncomputable def pluckerAlgHom (x : Fin k → M) :
    ChartAlgebra R (wedgeSingleton (A := R) x) →ₐ[R] ChartAlgebra R x :=
  let N₀ := chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R (ChartAlgebra R x))
  (chartHomEquiv R (wedgeSingleton (A := R) x) (ChartAlgebra R x)).symm
    ⟨functorPlucker N₀.1, functorPlucker_mem_chart_wedgeSingleton_tmul_iff.mpr N₀.2⟩

/-- Definitional formula for `Module.Grassmannian.ChartAlgebra.pluckerAlgHom`. -/
theorem pluckerAlgHom_def (x : Fin k → M) :
    pluckerAlgHom (R := R) x =
      let N₀ := chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R (ChartAlgebra R x))
      (chartHomEquiv R (wedgeSingleton (A := R) x) (ChartAlgebra R x)).symm
        ⟨functorPlucker N₀.1, functorPlucker_mem_chart_wedgeSingleton_tmul_iff.mpr N₀.2⟩ := (rfl)

/-- **Plücker chart coordinates on pure wedges equal universal transition determinants.**
`ChartAlgebra.pluckerAlgHom x` sends the universal generator at `y₀ ∧ ⋯ ∧ y_{k-1}` to
`ChartAlgebra.transitionDet R x y`. -/
@[simp]
theorem pluckerAlgHom_universalLinearMap_ιMulti (x y : Fin k → M) :
    pluckerAlgHom (R := R) x
      (universalLinearMap R (wedgeSingleton (A := R) x) (exteriorPower.ιMulti R k y) 0) =
      transitionDet R x y := by
  let A := ChartAlgebra R x
  let N₀ := chartHomEquiv R x A (AlgHom.id R A)
  let P₀ : chart A (fun i : Fin 1 ↦ (1 : A) ⊗ₜ[R] wedgeSingleton (A := R) x i) :=
    ⟨functorPlucker N₀.1, functorPlucker_mem_chart_wedgeSingleton_tmul_iff.mpr N₀.2⟩
  change (chartHomEquiv R (wedgeSingleton (A := R) x) A).symm P₀
    (universalLinearMap R (wedgeSingleton (A := R) x) (exteriorPower.ιMulti R k y) 0) = _
  rw [chartHomEquiv_symm_apply_universalLinearMap]
  let e := TauCeti.exteriorPower.equivBaseChange (R := R) (M := M) A k
  let φ : A ⊗[R] ⋀[R]^k M →ₗ[A] Fin 1 → A := (chartEquiv A _ P₀).1
  let ψ : Module.Dual A (⋀[A]^k (A ⊗[R] M)) :=
    (LinearEquiv.funUnique (Fin 1) A A).toLinearMap ∘ₗ φ ∘ₗ e.toLinearMap
  have hψ : ψ = pluckerChartFunctional N₀ := by
    apply eq_pluckerChartFunctional_of_le_ker
    · intro u hu
      rw [LinearMap.mem_ker]
      have hmem : e u ∈ P₀.1.toSubmodule := by
        change e u ∈ (functorPlucker N₀.1).toSubmodule
        rw [toSubmodule_functorPlucker_eq_map]
        exact ⟨u, hu, rfl⟩
      have hker0 : φ (e u) = 0 :=
        LinearMap.mem_ker.mp ((ker_chartEquiv_apply _ P₀).symm ▸ hmem)
      change (LinearEquiv.funUnique (Fin 1) A A) (φ (e u)) = 0
      rw [hker0, map_zero]
    · change (LinearEquiv.funUnique (Fin 1) A A)
        (φ (e (exteriorPower.ιMulti A k (fun i ↦ (1 : A) ⊗ₜ[R] x i)))) = 1
      have he : e (exteriorPower.ιMulti A k (fun i ↦ (1 : A) ⊗ₜ[R] x i)) =
          (1 : A) ⊗ₜ[R] wedgeSingleton (A := R) x 0 := by
        simp [e]
      rw [he]
      change φ ((fun i : Fin 1 ↦ (1 : A) ⊗ₜ[R] wedgeSingleton (A := R) x i) 0) 0 = 1
      rw [chartEquiv_apply_apply_self, Pi.single_eq_same]
  have hval : φ ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R k y) 0 =
      ψ (exteriorPower.ιMulti A k (fun i ↦ (1 : A) ⊗ₜ[R] y i)) := by
    change φ ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R k y) 0 =
      φ (e (exteriorPower.ιMulti A k (fun i ↦ (1 : A) ⊗ₜ[R] y i))) 0
    simp [e]
  change φ ((1 : A) ⊗ₜ[R] exteriorPower.ιMulti R k y) 0 = _
  rw [hval, hψ, pluckerChartFunctional_ιMulti_eq_det_chartMatrix, transitionDet_def]
  congr 1; ext i j
  simp only [N₀, chartMatrix_apply, chartEquiv_chartHomEquiv_apply_tmul, transitionMatrix_apply]
  rfl

/-- **Cramer's column-replacement formula** in `ChartAlgebra R x`: replacing the `j`-th entry of
`x` with `m` yields universal transition determinant `universalLinearMap R x m j`. -/
@[simp]
theorem transitionDet_update (x : Fin k → M) (j : Fin k) (m : M) :
    transitionDet R x (Function.update x j m) = universalLinearMap R x m j := by
  classical
  let T : Matrix (Fin k) (Fin k) (ChartAlgebra R x) := transitionMatrix R x (Function.update x j m)
  rw [transitionDet_def]
  change T.det = _
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single j]
    · simp [T]
    · intro c _ hcj; simp [T, Function.update_of_ne hcj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro σ _ hσ
    have hex : ∃ c, c ≠ j ∧ σ c ≠ c := by
      by_contra! hall
      apply hσ
      refine Equiv.ext fun c ↦ ?_
      by_cases hcj : c = j
      · subst hcj
        by_contra hσc
        exact hσc (σ.injective (hall (σ c) hσc))
      · exact hall c hcj
    obtain ⟨c, hcj, hσc⟩ := hex
    have hzero : T (σ c) c = 0 := by simp [T, Function.update_of_ne hcj, Pi.single_eq_of_ne hσc]
    have hprod : (∏ i, T (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hzero
    rw [hprod, smul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- Evaluating `ChartAlgebra.pluckerAlgHom x` at the column-replaced pure wedge
`exteriorPower.ιMulti R k (Function.update x j m)` recovers the universal chart coordinate
`ChartAlgebra.universalLinearMap R x m j`. -/
theorem pluckerAlgHom_universalLinearMap_update (x : Fin k → M) (j : Fin k) (m : M) :
    pluckerAlgHom (R := R) x
      (universalLinearMap R (wedgeSingleton (A := R) x)
        (exteriorPower.ιMulti R k (Function.update x j m)) 0) =
      universalLinearMap R x m j := by
  rw [pluckerAlgHom_universalLinearMap_ιMulti, transitionDet_update]

/-- **Surjectivity of the Plücker chart coordinate homomorphism** for arbitrary commutative rings
`R` and arbitrary `R`-modules `M`. -/
theorem pluckerAlgHom_surjective (x : Fin k → M) :
    Function.Surjective (pluckerAlgHom (R := R) x) := by
  let S : Subalgebra R (ChartAlgebra R x) := (pluckerAlgHom (R := R) x).range
  let ψ : M →ₗ[R] Fin k → S :=
    LinearMap.pi fun j ↦
      (LinearMap.proj j ∘ₗ universalLinearMap R x).codRestrict S.toSubmodule fun m ↦
        ⟨universalLinearMap R (wedgeSingleton (A := R) x)
            (exteriorPower.ιMulti R k (Function.update x j m)) 0,
          pluckerAlgHom_universalLinearMap_update x j m⟩
  have hψ : ∀ i : Fin k, ψ (x i) = Pi.single i 1 := fun i ↦ by
    ext j
    change universalLinearMap R x (x i) j = ((Pi.single i (1 : S) : Fin k → S) j).1
    rw [universalLinearMap_apply_self, Pi.single_apply, Pi.single_apply]
    split_ifs <;> rfl
  let g : ChartAlgebra R x →ₐ[R] S := (homEquiv R x).symm ⟨ψ, hψ⟩
  have hcomp : S.val.comp g = AlgHom.id R (ChartAlgebra R x) :=
    hom_ext R x fun m j ↦ by
      change (g (universalLinearMap R x m j) : ChartAlgebra R x) = universalLinearMap R x m j
      rw [homEquiv_symm_apply_universalLinearMap]
      rfl
  intro z
  have hz : (g z : ChartAlgebra R x) = z := AlgHom.congr_fun hcomp z
  exact hz ▸ (g z).2

end ChartAlgebra

/-- `ChartAlgebra.pluckerAlgHom x` classifies `functorPlucker` of the universal chart point over
`ChartAlgebra R x`. -/
@[simp]
theorem chartHomEquiv_pluckerAlgHom (x : Fin k → M) :
    (chartHomEquiv R (wedgeSingleton (A := R) x) (ChartAlgebra R x)
      (ChartAlgebra.pluckerAlgHom (R := R) x)).1 =
      functorPlucker (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R (ChartAlgebra R x))).1 := by
  change (chartHomEquiv R (wedgeSingleton (A := R) x) (ChartAlgebra R x)
    ((chartHomEquiv R (wedgeSingleton (A := R) x) (ChartAlgebra R x)).symm _)).1 = _
  rw [Equiv.apply_symm_apply]

/-- Precomposing `g : ChartAlgebra R x →ₐ[R] A` with `ChartAlgebra.pluckerAlgHom x` classifies
`functorPlucker (chartHomEquiv R x A g).1` in the chart at `wedgeSingleton x`. -/
theorem chartHomEquiv_comp_pluckerAlgHom {A : Type (max u v)} [CommRing A] [Algebra R A]
    (x : Fin k → M) (g : ChartAlgebra R x →ₐ[R] A) :
    (chartHomEquiv R (wedgeSingleton (A := R) x) A
      (g.comp (ChartAlgebra.pluckerAlgHom (R := R) x))).1 =
      functorPlucker (chartHomEquiv R x A g).1 := by
  rw [chartHomEquiv_comp, chartHomEquiv_pluckerAlgHom, ← functorPlucker_map,
    ← chartHomEquiv_comp, AlgHom.comp_id]

/-- For every `w : Fin 1 → ⋀[R]^k M`, the transition determinants from `w` to the pure-wedge
singletons `wedgeSingleton x` (`x : Fin k → M`) generate the unit ideal of `ChartAlgebra R w`. -/
theorem span_transitionDet_wedgeSingleton_eq_top (w : Fin 1 → ⋀[R]^k M) :
    Ideal.span (Set.range fun x : Fin k → M ↦
      ChartAlgebra.transitionDet R w (wedgeSingleton (A := R) x)) = ⊤ := by
  let u : ⋀[R]^k M →ₗ[R] ChartAlgebra R w :=
    LinearMap.proj (0 : Fin 1) ∘ₗ ChartAlgebra.universalLinearMap R w
  let I : Ideal (ChartAlgebra R w) :=
    Ideal.span (Set.range fun x : Fin k → M ↦
      ChartAlgebra.transitionDet R w (wedgeSingleton (A := R) x))
  rw [Ideal.eq_top_iff_one]
  have hw1 : u (w 0) = 1 := by
    change ChartAlgebra.universalLinearMap R w (w 0) 0 = 1
    rw [ChartAlgebra.universalLinearMap_apply_self, Pi.single_eq_same]
  rw [← hw1]
  refine Submodule.span_induction (p := fun z _ ↦ u z ∈ I)
    ?mem ?zero ?add ?smul (exteriorPower.ιMulti_span R k M ▸ Submodule.mem_top)
  · rintro _ ⟨x, rfl⟩
    have hdet : ChartAlgebra.transitionDet R w (wedgeSingleton (A := R) x) =
        u (exteriorPower.ιMulti R k x) := by
      rw [ChartAlgebra.transitionDet_def, Matrix.det_fin_one, ChartAlgebra.transitionMatrix_apply,
        wedgeSingleton_apply]
      rfl
    rw [← hdet]
    exact Ideal.subset_span ⟨x, rfl⟩
  · rw [map_zero]; exact I.zero_mem
  · intro z₁ z₂ _ _ hz₁ hz₂; rw [map_add]; exact I.add_mem hz₁ hz₂
  · intro r z _ hz
    rw [map_smul, ← IsScalarTower.algebraMap_smul (ChartAlgebra R w) r (u z), smul_eq_mul]
    exact I.mul_mem_left _ hz

end ChartPlucker

/-! ### 2. Glued Global and Projective Plücker Morphisms and Chart Pullback Squares -/

section SchemePlucker

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}

/-- The affine Plücker chart morphism
`Spec (.of (ChartAlgebra R x)) ⟶ Spec (.of (ChartAlgebra R (wedgeSingleton x)))` is a closed
immersion for every `x : Fin k → M`. -/
instance isClosedImmersion_spec_pluckerAlgHom (x : Fin k → M) :
    IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) x).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (ChartAlgebra.pluckerAlgHom_surjective x)

private theorem chart_hom_ext {X : Scheme.{u}} {f g : scheme R M k ⟶ X}
    (h : ∀ x : Fin k → M, chartι R x ≫ f = chartι R x ≫ g) : f = g :=
  (Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective :
    (scheme R M k).OpenCover).hom_ext f g h

private theorem overlap_plucker_eq (x y : Fin k → M) :
    Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
        (Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) x).toRingHom) ≫
          chartι R (wedgeSingleton (A := R) x)) =
      (Spec.map (CommRingCat.ofHom
          (transitionAlgEquiv R x y : OverlapAlgebra R y x →+* OverlapAlgebra R x y)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
        (Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) y).toRingHom) ≫
          chartι R (wedgeSingleton (A := R) y)) := by
  let f₁ : ChartAlgebra R x →ₐ[R] OverlapAlgebra R x y :=
    IsScalarTower.toAlgHom R (ChartAlgebra R x) (OverlapAlgebra R x y)
  let f₂ : ChartAlgebra R y →ₐ[R] OverlapAlgebra R x y :=
    (transitionAlgEquiv R x y : OverlapAlgebra R y x →ₐ[R] OverlapAlgebra R x y).comp
      (IsScalarTower.toAlgHom R (ChartAlgebra R y) (OverlapAlgebra R y x))
  have hf1 : CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) x).toRingHom ≫
      CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y)) =
      CommRingCat.ofHom ((f₁.comp (ChartAlgebra.pluckerAlgHom (R := R) x)) :
        ChartAlgebra R (wedgeSingleton (A := R) x) →+* OverlapAlgebra R x y) := by ext1; rfl
  have hf2 : CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) y).toRingHom ≫
      CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)) ≫
      CommRingCat.ofHom (transitionAlgEquiv R x y : OverlapAlgebra R y x →+* OverlapAlgebra R x y) =
      CommRingCat.ofHom ((f₂.comp (ChartAlgebra.pluckerAlgHom (R := R) y)) :
        ChartAlgebra R (wedgeSingleton (A := R) y) →+* OverlapAlgebra R x y) := by ext1; rfl
  rw [Category.assoc, ← Spec.map_comp_assoc, hf1, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    hf2, specMap_comp_chartι_eq_iff, chartHomEquiv_comp_pluckerAlgHom,
    chartHomEquiv_comp_pluckerAlgHom]
  congr 1
  rw [show (chartHomEquiv R x _ f₁).1 = (overlapHomEquiv R x y _ (AlgHom.id R _)).1 by
      rw [coe_overlapHomEquiv_apply, AlgHom.id_comp],
    show (chartHomEquiv R y _ f₂).1 = (overlapHomEquiv R y x _ ((AlgHom.id R _).comp
      (transitionAlgEquiv R x y : OverlapAlgebra R y x →ₐ[R] _))).1 by
      rw [coe_overlapHomEquiv_apply, AlgHom.id_comp],
    overlapHomEquiv_comp_transitionAlgEquiv]

variable (R M k) in
/-- The **global relative Plücker morphism** `scheme R M k ⟶ scheme R (⋀[R]^k M) 1` over
`Spec (.of R)`, glued across the standard affine charts `Spec (.of (ChartAlgebra R x))` from
`ChartAlgebra.pluckerAlgHom x`. -/
noncomputable def schemePluckerHom : scheme R M k ⟶ scheme R (⋀[R]^k M) 1 :=
  Multicoequalizer.desc _ _
    (fun x ↦ Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) x).toRingHom) ≫
      chartι R (wedgeSingleton (A := R) x))
    fun ⟨x, y⟩ ↦ by rw [GlueData.diagram_fst, GlueData.diagram_snd]; exact overlap_plucker_eq x y

/-- `schemePluckerHom R M k` restricts on each standard chart `chartι R x` to `Spec.map` of
`ChartAlgebra.pluckerAlgHom x` followed by `chartι R (wedgeSingleton x)`. -/
@[reassoc (attr := simp)]
theorem chartι_schemePluckerHom (x : Fin k → M) :
    chartι R x ≫ schemePluckerHom R M k =
      Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) x).toRingHom) ≫
        chartι R (wedgeSingleton (A := R) x) :=
  Multicoequalizer.π_desc _ _ _ _ _

variable (R M k) in
/-- `schemePluckerHom R M k` commutes with the structure morphisms `toSpec` over `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem schemePluckerHom_toSpec :
    schemePluckerHom R M k ≫ toSpec R (⋀[R]^k M) 1 = toSpec R M k := by
  refine chart_hom_ext fun x ↦ ?_
  rw [chartι_schemePluckerHom_assoc, chartι_toSpec, chartι_toSpec, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (ChartAlgebra.pluckerAlgHom (R := R) x).commutes r)

/-- Helper lemma proving `toSchemeHom` naturality for morphisms into `scheme R P 1`. -/
private theorem toSchemeHom_comp_plucker_aux {P : Type u} [AddCommGroup P] [Module R P]
    (f : scheme R M k ⟶ scheme R P 1) (ω : (Fin k → M) → (Fin 1 → P))
    (φ : ∀ x : Fin k → M, ChartAlgebra R (ω x) →ₐ[R] ChartAlgebra R x)
    (hf : ∀ x : Fin k → M, chartι R x ≫ f =
      Spec.map (CommRingCat.ofHom (φ x).toRingHom) ≫ chartι R (ω x))
    {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) (FN : G(1, A ⊗[R] P; A))
    (hFN : ∀ (a : A) (x : Fin k → M)
      (g : ChartAlgebra R x →ₐ[R] Localization.Away a),
      (chartHomEquiv R x (Localization.Away a) g).1 =
        map (IsScalarTower.toAlgHom R A (Localization.Away a)) N →
      (chartHomEquiv R (ω x) (Localization.Away a) (g.comp (φ x))).1 =
        map (IsScalarTower.toAlgHom R A (Localization.Away a)) FN) :
    toSchemeHom N ≫ f = toSchemeHom FN := by
  let s : Set A := {a | ∃ x : Fin k → M, a ∈ chartLocus N (fun i ↦ (1 : A) ⊗ₜ[R] x i)}
  have hs : Ideal.span s = ⊤ := eq_top_iff.mpr <| (iSup_chartLocus_tmul_eq_top N).ge.trans <|
    iSup_le fun x _ ha ↦ Ideal.subset_span ⟨x, ha⟩
  refine TauCeti.AlgebraicGeometry.Spec.hom_ext_of_span_eq_top s hs fun a ↦ ?_
  obtain ⟨x, hx⟩ := a.2
  have hmem : map (IsScalarTower.toAlgHom R A (Localization.Away a.1)) N ∈
      chart (Localization.Away a.1) (fun i ↦ (1 : Localization.Away a.1) ⊗ₜ[R] x i) :=
    (map_mem_chart_iff _ N _).2 <| Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ hx) (IsLocalization.Away.algebraMap_isUnit a.1)
  let g := (chartHomEquiv R x (Localization.Away a.1)).symm ⟨_, hmem⟩
  have hg : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a.1))) ≫ toSchemeHom N =
      Spec.map (CommRingCat.ofHom (g : _ →+* _)) ≫ chartι R x :=
    (specMap_comp_toSchemeHom_eq_iff N (IsScalarTower.toAlgHom R A _) x g).2 (by simp [g])
  rw [reassoc_of% hg, hf x, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  exact ((specMap_comp_toSchemeHom_eq_iff FN (IsScalarTower.toAlgHom R A _) (ω x)
    (g.comp (φ x))).2 (hFN a.1 x g (by simp [g])).symm).symm

/-- `schemePluckerHom R M k` intertwines universal affine point morphisms `toSchemeHom` with
`functorPlucker`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_schemePluckerHom {A : Type u} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] M; A)) :
    toSchemeHom N ≫ schemePluckerHom R M k = toSchemeHom (functorPlucker N) :=
  toSchemeHom_comp_plucker_aux (schemePluckerHom R M k) (wedgeSingleton (A := R))
    (ChartAlgebra.pluckerAlgHom (R := R)) chartι_schemePluckerHom N (functorPlucker N)
    fun _ x g hg ↦ by rw [chartHomEquiv_comp_pluckerAlgHom, hg, functorPlucker_map]

variable (R M k) in
/-- The **projective Plücker morphism**
`scheme R M k ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (⋀[R]^k M))`, defined by
composing `schemePluckerHom R M k` with `(rankOneIsoProj R (⋀[R]^k M)).hom`. -/
noncomputable def projPluckerHom :
    scheme R M k ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (⋀[R]^k M)) :=
  schemePluckerHom R M k ≫ (rankOneIsoProj R (⋀[R]^k M)).hom

variable (R M k) in
/-- Definitional formula for `Module.Grassmannian.projPluckerHom`. -/
theorem projPluckerHom_def :
    projPluckerHom R M k = schemePluckerHom R M k ≫ (rankOneIsoProj R (⋀[R]^k M)).hom := (rfl)

variable (R M k) in
/-- `projPluckerHom R M k` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projPluckerHom_toSpec :
    projPluckerHom R M k ≫ TauCeti.SymmetricAlgebra.projToSpec R (⋀[R]^k M) =
      toSpec R M k := by
  rw [projPluckerHom_def, Category.assoc, rankOneIsoProj_hom_projToSpec, schemePluckerHom_toSpec]

private theorem mem_chart_of_toSchemeHom_eq_chartι {P : Type u} [AddCommGroup P] [Module R P]
    {k' : ℕ} {A : Type u} [CommRing A] [Algebra R A] (Q : G(k', A ⊗[R] P; A))
    (w : Fin k' → P) (gX : ChartAlgebra R w →ₐ[R] A)
    (hpl : toSchemeHom Q = Spec.map (CommRingCat.ofHom (gX : _ →+* A)) ≫ chartι R w) :
    Q ∈ chart A (fun i : Fin k' ↦ (1 : A) ⊗ₜ[R] w i) := by
  have hid : CommRingCat.ofHom ((AlgHom.id R A : A →ₐ[R] A) : A →+* A) = 𝟙 _ := rfl
  have h1 := (specMap_comp_toSchemeHom_eq_iff Q (AlgHom.id R A) w gX).mp
    (by rw [hid, Spec.map_id, Category.id_comp, hpl])
  rw [map_id k' (CommAlgCat.of R A)] at h1
  exact h1 ▸ (chartHomEquiv R w A gX).2

private theorem factors_through_chartι_of_spec {P : Type u} [AddCommGroup P] [Module R P]
    (f : scheme R M k ⟶ scheme R P 1) (hfSpec : f ≫ toSpec R P 1 = toSpec R M k)
    (F : ∀ {A : Type u} [CommRing A] [Algebra R A], G(k, A ⊗[R] M; A) → G(1, A ⊗[R] P; A))
    (hfPt : ∀ {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)),
      toSchemeHom N ≫ f = toSchemeHom (F N))
    (x : Fin k → M) (w : Fin 1 → P)
    (hmem_iff : ∀ {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)),
      F N ∈ chart A (fun i : Fin 1 ↦ (1 : A) ⊗ₜ[R] w i) →
        N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i))
    {T : Scheme.{u}} (fst : T ⟶ scheme R M k) (snd : T ⟶ Spec (.of (ChartAlgebra R w)))
    (hcond : fst ≫ f = snd ≫ chartι R w)
    {κ : CommRingCat.{u}} (iTp : Spec κ ⟶ T) :
    ∃ h : Spec κ ⟶ Spec (.of (ChartAlgebra R x)), iTp ≫ fst = h ≫ chartι R x := by
  let K : Type u := κ
  let iK : Spec (.of K) ⟶ T := iTp
  let φR : CommRingCat.of R ⟶ κ := Spec.preimage (iTp ≫ fst ≫ toSpec R M k)
  let : Algebra R K := φR.hom.toAlgebra
  have hκ : (iK ≫ fst) ≫ toSpec R M k = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    change iTp ≫ fst ≫ toSpec R M k = Spec.map (CommRingCat.ofHom φR.hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨Np, hNp⟩ := exists_toSchemeHom_eq (A := K) (iK ≫ fst) hκ
  let φX : CommRingCat.of (ChartAlgebra R w) ⟶ κ := Spec.preimage (iTp ≫ snd)
  have hφX : iTp ≫ snd = Spec.map φX := (Spec.map_preimage _).symm
  have hφXR : CommRingCat.ofHom (algebraMap R (ChartAlgebra R w)) ≫ φX =
      CommRingCat.ofHom (algebraMap R K) := by
    apply Spec.map_injective
    have lhs_eq : Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R w)) ≫ φX) =
        iTp ≫ snd ≫ chartι R w ≫ toSpec R P 1 := by
      rw [Spec.map_comp, ← hφX, ← chartι_toSpec, Category.assoc]
    rw [lhs_eq, ← reassoc_of% hcond, hfSpec]
    exact hκ
  let gX : ChartAlgebra R w →ₐ[R] K :=
    { φX.hom with commutes' := fun r ↦ congr(($hφXR).hom r) }
  have hpl : toSchemeHom (F Np) = Spec.map (CommRingCat.ofHom (gX : _ →+* K)) ≫ chartι R w := by
    rw [← hfPt Np, hNp]
    change (iTp ≫ fst) ≫ f = Spec.map φX ≫ chartι R w
    rw [Category.assoc, hcond, ← Category.assoc, hφX]
  have hmem_N : Np ∈ chart K (fun i ↦ (1 : K) ⊗ₜ[R] x i) :=
    hmem_iff Np (mem_chart_of_toSchemeHom_eq_chartι (F Np) w gX hpl)
  let gx := (chartHomEquiv R x K).symm ⟨Np, hmem_N⟩
  refine ⟨Spec.map (CommRingCat.ofHom (gx : _ →+* K)), hNp.symm.trans ?_⟩
  exact (congrArg toSchemeHom (show Np = (chartHomEquiv R x K gx).1 by simp [gx])).trans
    (toSchemeHom_chartHomEquiv x gx)

private theorem mem_range_chartι_of_pullback_aux {P : Type u} [AddCommGroup P] [Module R P]
    (f : scheme R M k ⟶ scheme R P 1) (hfSpec : f ≫ toSpec R P 1 = toSpec R M k)
    (F : ∀ {A : Type u} [CommRing A] [Algebra R A], G(k, A ⊗[R] M; A) → G(1, A ⊗[R] P; A))
    (hfPt : ∀ {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)),
      toSchemeHom N ≫ f = toSchemeHom (F N))
    (x : Fin k → M) (w : Fin 1 → P)
    (hmem_iff : ∀ {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)),
      F N ∈ chart A (fun i : Fin 1 ↦ (1 : A) ⊗ₜ[R] w i) →
        N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i))
    {T : Scheme.{u}} (fst : T ⟶ scheme R M k) (snd : T ⟶ Spec (.of (ChartAlgebra R w)))
    (hcond : fst ≫ f = snd ≫ chartι R w) :
    Set.range fst ⊆ Set.range (chartι R x) := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨h, hh⟩ := factors_through_chartι_of_spec f hfSpec F hfPt x w hmem_iff fst snd hcond
    (T.fromSpecResidueField p)
  have hp_mem : fst p ∈ Set.range (T.fromSpecResidueField p ≫ fst) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.range_fromSpecResidueField, Set.image_singleton]
    exact Set.mem_singleton _
  rw [hh] at hp_mem
  obtain ⟨q, hq⟩ := hp_mem
  exact ⟨h q, hq⟩

/-- **Cartesian chart pullback square for the global Plücker morphism.**
For every `x : Fin k → M`, the inverse image of the exterior singleton chart
`chartι R (wedgeSingleton x)` along `schemePluckerHom R M k` is the standard Grassmannian chart
`chartι R x`, with top horizontal morphism `Spec.map` of `ChartAlgebra.pluckerAlgHom x`. -/
theorem isPullback_chartι_schemePluckerHom (x : Fin k → M) :
    IsPullback (chartι R x)
      (Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) x).toRingHom))
      (schemePluckerHom R M k) (chartι R (wedgeSingleton (A := R) x)) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (chartι_schemePluckerHom x)
    (fun s ↦ IsOpenImmersion.lift (chartι R x) s.fst
      (mem_range_chartι_of_pullback_aux (schemePluckerHom R M k) (schemePluckerHom_toSpec R M k)
        functorPlucker toSchemeHom_schemePluckerHom x (wedgeSingleton (A := R) x)
        (fun _ h ↦ functorPlucker_mem_chart_wedgeSingleton_tmul_iff.mp h)
        s.fst s.snd s.condition))
    (fun s ↦ IsOpenImmersion.lift_fac _ _ _)
    (fun s ↦ ?_)
    (fun s m hm₁ _ ↦ IsOpenImmersion.lift_uniq _ _ _ m hm₁))
  rw [← cancel_mono (chartι R (wedgeSingleton (A := R) x)), Category.assoc,
    ← chartι_schemePluckerHom, ← Category.assoc, IsOpenImmersion.lift_fac, s.condition]

end SchemePlucker

/-! ### 3. Unconditional Global Plücker and Flag Plücker Closed Immersions -/

section ClosedImmersion

universe u

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

private theorem isClosedImmersion_of_chart_cover {X : Scheme.{u}} {P : Type u}
    [AddCommGroup P] [Module R P] {k' : ℕ} {f : X ⟶ scheme R P k'}
    (h : ∀ w : Fin k' → P, IsClosedImmersion (pullback.snd f (chartι R w))) :
    IsClosedImmersion f := by
  let 𝒰 : (scheme R P k').OpenCover :=
    Scheme.Cover.mkOfCovers (Fin k' → P) _ (chartι R) chartι_jointly_surjective
  exact IsZariskiLocalAtTarget.of_openCover 𝒰 fun w ↦ h w

private theorem isClosedImmersion_of_plucker_cover {X : Scheme.{u}} {P : Type u}
    [AddCommGroup P] [Module R P] {ι : Type u} (f : X ⟶ scheme R P 1)
    (cX : ι → Scheme.{u}) (ιX : ∀ i, cX i ⟶ X) (ω : ι → (Fin 1 → P))
    (pMap : ∀ i, cX i ⟶ Spec (.of (ChartAlgebra R (ω i))))
    (hclosed : ∀ i, IsClosedImmersion (pMap i))
    (hpb : ∀ i, IsPullback (ιX i) (pMap i) f (chartι R (ω i)))
    (hspan : ∀ w : Fin 1 → P,
      Ideal.span (Set.range fun i : ι ↦ ChartAlgebra.transitionDet R w (ω i)) = ⊤) :
    IsClosedImmersion f := by
  refine isClosedImmersion_of_chart_cover R fun w ↦ ?_
  let g₁ : pullback f (chartι R w) ⟶ Spec (.of (ChartAlgebra R w)) :=
    pullback.snd f (chartι R w)
  let 𝒱 : (Spec (.of (ChartAlgebra R w))).OpenCover :=
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (ChartAlgebra R w))
      (fun i : ι ↦ ChartAlgebra.transitionDet R w (ω i)) (hspan w)).openCover
  refine IsZariskiLocalAtTarget.of_openCover 𝒱 fun i ↦ ?_
  let i₀ : ι := i
  let vMap : Spec (.of (OverlapAlgebra R w (ω i₀))) ⟶ Spec (.of (ChartAlgebra R w)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R w) (OverlapAlgebra R w (ω i₀))))
  change IsClosedImmersion (pullback.snd g₁ vMap)
  have hpaste : IsPullback (pullback.fst g₁ vMap ≫ pullback.fst f (chartι R w))
      (pullback.snd g₁ vMap) f (vMap ≫ chartι R w) :=
    (IsPullback.of_hasPullback g₁ vMap).paste_horiz (IsPullback.of_hasPullback f (chartι R w))
  let gX : Spec (.of (OverlapAlgebra R w (ω i₀))) ⟶ Spec (.of (ChartAlgebra R (ω i₀))) :=
    Spec.map (CommRingCat.ofHom
        (transitionAlgEquiv R w (ω i₀) :
          OverlapAlgebra R (ω i₀) w →+* OverlapAlgebra R w (ω i₀))) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap (ChartAlgebra R (ω i₀)) (OverlapAlgebra R (ω i₀) w)))
  have htrans : vMap ≫ chartι R w = gX ≫ chartι R (ω i₀) := by
    dsimp only [vMap, gX]; rw [Category.assoc]; exact (transition_chartι w (ω i₀)).symm
  rw [htrans] at hpaste
  have hsq_top : IsPullback (pullback.fst (pMap i₀) gX) (pullback.snd (pMap i₀) gX)
      (pMap i₀) gX :=
    IsPullback.of_hasPullback (pMap i₀) gX
  have hpaste2 : IsPullback (pullback.fst (pMap i₀) gX ≫ ιX i₀) (pullback.snd (pMap i₀) gX)
      f (gX ≫ chartι R (ω i₀)) :=
    hsq_top.paste_horiz (hpb i₀)
  have hclosed_snd : IsClosedImmersion (pullback.snd (pMap i₀) gX) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq_top (hclosed i₀)
  let iso := hpaste.isoIsPullback X (Spec (.of (OverlapAlgebra R w (ω i₀)))) hpaste2
  have heq : pullback.snd g₁ vMap = iso.hom ≫ pullback.snd (pMap i₀) gX := by simp [iso]
  rw [heq]; infer_instance

/-- **The global relative Plücker morphism is unconditionally a closed immersion** for every
commutative ring `R`, every `R`-module `M` (with zero finiteness, freeness, or projectivity
hypotheses), and every `k : ℕ`. -/
instance isClosedImmersion_schemePluckerHom (k : ℕ) :
    IsClosedImmersion (schemePluckerHom R M k) :=
  isClosedImmersion_of_plucker_cover R (schemePluckerHom R M k)
    (fun x : Fin k → M ↦ Spec (.of (ChartAlgebra R x))) (chartι R)
    (wedgeSingleton (A := R))
    (fun x ↦ Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := R) x).toRingHom))
    isClosedImmersion_spec_pluckerAlgHom
    isPullback_chartι_schemePluckerHom
    span_transitionDet_wedgeSingleton_eq_top

/-- **The projective Plücker morphism is unconditionally a closed immersion** for every commutative
ring `R`, every `R`-module `M`, and every `k : ℕ`. -/
instance isClosedImmersion_projPluckerHom (k : ℕ) :
    IsClosedImmersion (projPluckerHom R M k) := by rw [projPluckerHom_def]; infer_instance

/-- The **relative two-step incidence flag Plücker morphism**
`incidenceFlagScheme R M k₁ k₂ ⟶ pullback (toSpec R (⋀[R]^k₁ M) 1) (toSpec R (⋀[R]^k₂ M) 1)`,
defined by composing `incidenceFlagSubschemeι R M k₁ k₂` with the fiber-product Plücker map
`schemePluckerHom R M k₁ ×_{Spec R} schemePluckerHom R M k₂`. -/
noncomputable def flagPluckerHom (k₁ k₂ : ℕ) :
    incidenceFlagScheme R M k₁ k₂ ⟶
      pullback (toSpec R (⋀[R]^k₁ M) 1) (toSpec R (⋀[R]^k₂ M) 1) :=
  incidenceFlagSubschemeι R M k₁ k₂ ≫
    pullback.map (toSpec R M k₁) (toSpec R M k₂)
      (toSpec R (⋀[R]^k₁ M) 1) (toSpec R (⋀[R]^k₂ M) 1)
      (schemePluckerHom R M k₁) (schemePluckerHom R M k₂) (𝟙 (Spec (.of R)))
      ((Category.comp_id _).trans (schemePluckerHom_toSpec R M k₁).symm)
      ((Category.comp_id _).trans (schemePluckerHom_toSpec R M k₂).symm)

/-- Definitional formula for `Module.Grassmannian.flagPluckerHom`. -/
theorem flagPluckerHom_def (k₁ k₂ : ℕ) :
    flagPluckerHom R M k₁ k₂ =
      incidenceFlagSubschemeι R M k₁ k₂ ≫
        pullback.map (toSpec R M k₁) (toSpec R M k₂)
          (toSpec R (⋀[R]^k₁ M) 1) (toSpec R (⋀[R]^k₂ M) 1)
          (schemePluckerHom R M k₁) (schemePluckerHom R M k₂) (𝟙 (Spec (.of R)))
          ((Category.comp_id _).trans (schemePluckerHom_toSpec R M k₁).symm)
          ((Category.comp_id _).trans (schemePluckerHom_toSpec R M k₂).symm) := (rfl)

variable {R M}

/-- First projection of `flagPluckerHom R M k₁ k₂` equals `incidenceFlagFst ≫ schemePluckerHom`. -/
@[reassoc (attr := simp)]
theorem flagPluckerHom_fst (k₁ k₂ : ℕ) :
    flagPluckerHom R M k₁ k₂ ≫ pullback.fst (toSpec R (⋀[R]^k₁ M) 1) (toSpec R (⋀[R]^k₂ M) 1) =
      incidenceFlagFst R M k₁ k₂ ≫ schemePluckerHom R M k₁ := by
  let subι : incidenceFlagScheme R M k₁ k₂ ⟶ pullback (toSpec R M k₁) (toSpec R M k₂) :=
    incidenceFlagSubschemeι R M k₁ k₂
  change (subι ≫ pullback.map _ _ _ _ _ _ (𝟙 _) _ _) ≫ pullback.fst _ _ =
    (subι ≫ pullback.fst _ _) ≫ _
  rw [Category.assoc, pullback.lift_fst, Category.assoc]

/-- Second projection of `flagPluckerHom R M k₁ k₂` equals `incidenceFlagSnd ≫ schemePluckerHom`. -/
@[reassoc (attr := simp)]
theorem flagPluckerHom_snd (k₁ k₂ : ℕ) :
    flagPluckerHom R M k₁ k₂ ≫ pullback.snd (toSpec R (⋀[R]^k₁ M) 1) (toSpec R (⋀[R]^k₂ M) 1) =
      incidenceFlagSnd R M k₁ k₂ ≫ schemePluckerHom R M k₂ := by
  let subι : incidenceFlagScheme R M k₁ k₂ ⟶ pullback (toSpec R M k₁) (toSpec R M k₂) :=
    incidenceFlagSubschemeι R M k₁ k₂
  change (subι ≫ pullback.map _ _ _ _ _ _ (𝟙 _) _ _) ≫ pullback.snd _ _ =
    (subι ≫ pullback.snd _ _) ≫ _
  rw [Category.assoc, pullback.lift_snd, Category.assoc]

/-- `flagPluckerHom R M k₁ k₂` commutes with structure morphisms over `Spec (.of R)`. -/
@[reassoc]
theorem flagPluckerHom_toSpec (k₁ k₂ : ℕ) :
    flagPluckerHom R M k₁ k₂ ≫
        (pullback.fst (toSpec R (⋀[R]^k₁ M) 1) (toSpec R (⋀[R]^k₂ M) 1) ≫
          toSpec R (⋀[R]^k₁ M) 1) =
      incidenceFlagToSpec R M k₁ k₂ := by
  rw [← Category.assoc, flagPluckerHom_fst, Category.assoc, schemePluckerHom_toSpec,
    incidenceFlagFst_toSpec]

/-- Action of `flagPluckerHom R M k₁ k₂` on `Spec (.of A)`-valued nested flag points classified via
`incidenceFlagHomEquiv`. -/
@[reassoc (attr := simp)]
theorem incidenceFlagHomEquiv_comp_flagPluckerHom {k₁ k₂ : ℕ} {A : Type u} [CommRing A]
    [Algebra R A]
    (p : {p : G(k₁, A ⊗[R] M; A) × G(k₂, A ⊗[R] M; A) // p.1.toSubmodule ≤ p.2.toSubmodule}) :
    (incidenceFlagHomEquiv R M k₁ k₂ A p).1 ≫ flagPluckerHom R M k₁ k₂ =
      pullback.lift (toSchemeHom (functorPlucker p.1.1)) (toSchemeHom (functorPlucker p.1.2))
        ((toSchemeHom_toSpec _).trans (toSchemeHom_toSpec _).symm) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, flagPluckerHom_fst, incidenceFlagHomEquiv_apply_comp_fst_assoc,
      toSchemeHom_schemePluckerHom, pullback.lift_fst]
  · rw [Category.assoc, flagPluckerHom_snd, incidenceFlagHomEquiv_apply_comp_snd_assoc,
      toSchemeHom_schemePluckerHom, pullback.lift_snd]

private theorem isClosedImmersion_comp_pullback_map {Z S X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S} {g₁ : Y₁ ⟶ S} {g₂ : Y₂ ⟶ S}
    (j : Z ⟶ pullback f₁ f₂) (hj : IsClosedImmersion j)
    (i₁ : X₁ ⟶ Y₁) (i₂ : X₂ ⟶ Y₂) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (e₁ : f₁ = i₁ ≫ g₁) (e₂ : f₂ = i₂ ≫ g₂) :
    IsClosedImmersion
      (j ≫ pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S)
        ((Category.comp_id _).trans e₁) ((Category.comp_id _).trans e₂)) := by
  have : MorphismProperty.IsStableUnderComposition (@IsClosedImmersion) :=
    (inferInstance :
      MorphismProperty.IsMultiplicative (@IsClosedImmersion)).toIsStableUnderComposition
  have : IsClosedImmersion
      (pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S)
        ((Category.comp_id _).trans e₁) ((Category.comp_id _).trans e₂)) :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstance : IsClosedImmersion i₁) (inferInstance : IsClosedImmersion i₂) e₁ e₂
  exact @IsClosedImmersion.comp _ _ _ j _ hj this

variable (R M) in
/-- **The incidence flag Plücker morphism is unconditionally a closed immersion** for every
commutative ring `R`, every `R`-module `M`, and all `k₁ k₂ : ℕ`. -/
instance isClosedImmersion_flagPluckerHom (k₁ k₂ : ℕ) :
    IsClosedImmersion (flagPluckerHom R M k₁ k₂) :=
  isClosedImmersion_comp_pullback_map
    (f₁ := toSpec R M k₁) (f₂ := toSpec R M k₂)
    (g₁ := toSpec R (⋀[R]^k₁ M) 1) (g₂ := toSpec R (⋀[R]^k₂ M) 1)
    (incidenceFlagSubschemeι R M k₁ k₂)
    (isClosedImmersion_incidenceFlagSubschemeι R M k₁ k₂)
    (schemePluckerHom R M k₁) (schemePluckerHom R M k₂)
    (schemePluckerHom_toSpec R M k₁).symm
    (schemePluckerHom_toSpec R M k₂).symm

end ClosedImmersion

/-! ### 4. Explicit `[Nontrivial]` Witnesses over `ℤ` -/

section IntWitnesses

private noncomputable def ringFlagPlane {R : Type} [CommRing R] (c : Fin 2 → Fin 3)
    (hc : Function.Injective c) : G(2, R ⊗[R] (Fin 3 → R); R) :=
  ((chartBaseChangeEquiv R R (fun i : Fin 2 ↦ (Pi.single (c i) 1 : Fin 3 → R))).symm
    ⟨LinearMap.funLeft R R c, fun i ↦ by
      ext j
      change (Pi.single (c i) 1 : Fin 3 → R) (c j) = (Pi.single i 1 : Fin 2 → R) j
      simp only [Pi.single_apply, hc.eq_iff]⟩).1

private noncomputable def ringFlagLine0 (R : Type) [CommRing R] : G(1, R ⊗[R] (Fin 3 → R); R) :=
  ((chartBaseChangeEquiv R R (fun _ : Fin 1 ↦ (Pi.single (0 : Fin 3) 1 : Fin 3 → R))).symm
    ⟨LinearMap.funLeft R R (fun _ : Fin 1 ↦ (0 : Fin 3)), fun i ↦ by
      fin_cases i; ext j; fin_cases j; simp⟩).1

private theorem ringFlagPlane_le_line0 {R : Type} [CommRing R] (c : Fin 2 → Fin 3)
    (hc : Function.Injective c) (hc0 : c 0 = 0) :
    (ringFlagPlane (R := R) c hc).toSubmodule ≤ (ringFlagLine0 R).toSubmodule := by
  intro z hz
  have hz_ker : z ∈ LinearMap.ker ((LinearMap.funLeft R R c).liftBaseChange R) := by
    rwa [ringFlagPlane, toSubmodule_chartBaseChangeEquiv_symm_apply] at hz
  rw [ringFlagLine0, toSubmodule_chartBaseChangeEquiv_symm_apply, LinearMap.mem_ker]
  rw [LinearMap.mem_ker] at hz_ker
  have hcomp : (LinearMap.funLeft R R (fun _ : Fin 1 ↦ (0 : Fin 3))).liftBaseChange R =
      LinearMap.funLeft R R (fun _ : Fin 1 ↦ (0 : Fin 2)) ∘ₗ
        (LinearMap.funLeft R R c).liftBaseChange R := by
    ext m j; fin_cases j
    simp [hc0]
  rw [hcomp, LinearMap.comp_apply, hz_ker, map_zero]

private theorem ringFlagPlane_ne {R : Type} [CommRing R] [Nontrivial R]
    {c₁ c₂ : Fin 2 → Fin 3} (hc₁ : Function.Injective c₁) (hc₂ : Function.Injective c₂)
    (h10 : c₁ 1 ≠ c₂ 0) (h11 : c₁ 1 ≠ c₂ 1) :
    ringFlagPlane (R := R) c₁ hc₁ ≠ ringFlagPlane (R := R) c₂ hc₂ := by
  intro h
  have hsub := congrArg Grassmannian.toSubmodule h
  let v : R ⊗[R] (Fin 3 → R) := (1 : R) ⊗ₜ[R] Pi.single (c₁ 1) 1
  have hv₂ : v ∈ (ringFlagPlane (R := R) c₂ hc₂).toSubmodule := by
    rw [ringFlagPlane, toSubmodule_chartBaseChangeEquiv_symm_apply, LinearMap.mem_ker]
    ext j; fin_cases j
    · simp [v, Pi.single_eq_of_ne h10.symm]
    · simp [v, Pi.single_eq_of_ne h11.symm]
  have hv₁ : v ∈ (ringFlagPlane (R := R) c₁ hc₁).toSubmodule := hsub ▸ hv₂
  rw [ringFlagPlane, toSubmodule_chartBaseChangeEquiv_symm_apply, LinearMap.mem_ker] at hv₁
  have h1 : (1 : R) = 0 := by simpa [v] using congrFun hv₁ 1
  exact one_ne_zero h1

private theorem exists_distinct_flagPluckerHom_fin_three (R : Type) [CommRing R] [Nontrivial R] :
    ∃ f₁ f₂ : Spec (.of R) ⟶ incidenceFlagScheme R (Fin 3 → R) 2 1,
      f₁ ≫ incidenceFlagToSpec R (Fin 3 → R) 2 1 = 𝟙 (Spec (.of R)) ∧
        f₂ ≫ incidenceFlagToSpec R (Fin 3 → R) 2 1 = 𝟙 (Spec (.of R)) ∧
        f₁ ≠ f₂ ∧
        f₁ ≫ flagPluckerHom R (Fin 3 → R) 2 1 ≠ f₂ ≫ flagPluckerHom R (Fin 3 → R) 2 1 := by
  have hc01 : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide
  have hc02 : Function.Injective (![0, 2] : Fin 2 → Fin 3) := by decide
  have hne : ringFlagPlane (R := R) ![0, 1] hc01 ≠ ringFlagPlane (R := R) ![0, 2] hc02 :=
    ringFlagPlane_ne hc01 hc02 (by decide) (by decide)
  let p₁ : {p : G(2, R ⊗[R] (Fin 3 → R); R) × G(1, R ⊗[R] (Fin 3 → R); R) //
      p.1.toSubmodule ≤ p.2.toSubmodule} :=
    ⟨(ringFlagPlane ![0, 1] hc01, ringFlagLine0 R), ringFlagPlane_le_line0 ![0, 1] hc01 rfl⟩
  let p₂ : {p : G(2, R ⊗[R] (Fin 3 → R); R) × G(1, R ⊗[R] (Fin 3 → R); R) //
      p.1.toSubmodule ≤ p.2.toSubmodule} :=
    ⟨(ringFlagPlane ![0, 2] hc02, ringFlagLine0 R), ringFlagPlane_le_line0 ![0, 2] hc02 rfl⟩
  let h₁ := incidenceFlagHomEquiv R (Fin 3 → R) 2 1 R p₁
  let h₂ := incidenceFlagHomEquiv R (Fin 3 → R) 2 1 R p₂
  have hid : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
    rw [RingHom.algebraMap_toAlgebra]; exact Spec.map_id (CommRingCat.of R)
  refine ⟨h₁.1, h₂.1, h₁.2.trans hid, h₂.2.trans hid, ?_, ?_⟩
  · intro heq
    have hp : p₁ = p₂ := (incidenceFlagHomEquiv R (Fin 3 → R) 2 1 R).injective (Subtype.ext heq)
    exact hne (congrArg (fun q ↦ q.1.1) hp)
  · intro hpl
    have hfst := congrArg (· ≫ pullback.fst (toSpec R (⋀[R]^2 (Fin 3 → R)) 1)
      (toSpec R (⋀[R]^1 (Fin 3 → R)) 1)) hpl
    dsimp only [h₁, h₂] at hfst
    rw [Category.assoc, Category.assoc, flagPluckerHom_fst,
      incidenceFlagHomEquiv_apply_comp_fst_assoc, incidenceFlagHomEquiv_apply_comp_fst_assoc,
      toSchemeHom_schemePluckerHom, toSchemeHom_schemePluckerHom] at hfst
    exact hne (functorPlucker_injective (toSchemeHom_injective hfst))

/-- **Active `[Nontrivial]` flag Plücker witness over `ℤ`**: there exist two distinct `ℤ`-points of
`incidenceFlagScheme ℤ (Fin 3 → ℤ) 2 1` over `Spec (.of ℤ)` whose compositions with
`flagPluckerHom ℤ (Fin 3 → ℤ) 2 1` remain distinct. -/
theorem exists_distinct_flagPluckerHom_fin_three_int :
    ∃ f₁ f₂ : Spec (.of ℤ) ⟶ incidenceFlagScheme ℤ (Fin 3 → ℤ) 2 1,
      f₁ ≫ incidenceFlagToSpec ℤ (Fin 3 → ℤ) 2 1 = 𝟙 (Spec (.of ℤ)) ∧
        f₂ ≫ incidenceFlagToSpec ℤ (Fin 3 → ℤ) 2 1 = 𝟙 (Spec (.of ℤ)) ∧
        f₁ ≠ f₂ ∧
        f₁ ≫ flagPluckerHom ℤ (Fin 3 → ℤ) 2 1 ≠ f₂ ≫ flagPluckerHom ℤ (Fin 3 → ℤ) 2 1 :=
  exists_distinct_flagPluckerHom_fin_three ℤ

private noncomputable def sympFunctional4 : Module.Dual ℤ (⋀[ℤ]^2 (Fin 4 → ℤ)) :=
  exteriorPower.pairingDual ℤ (Fin 4 → ℤ) 2
    (exteriorPower.ιMulti ℤ 2
        ![(LinearMap.proj (0 : Fin 4) : Module.Dual ℤ (Fin 4 → ℤ)),
          LinearMap.proj (1 : Fin 4)] +
      exteriorPower.ιMulti ℤ 2
        ![(LinearMap.proj (2 : Fin 4) : Module.Dual ℤ (Fin 4 → ℤ)),
          LinearMap.proj (3 : Fin 4)])

private theorem sympFunctional4_apply_ιMulti (v : Fin 2 → (Fin 4 → ℤ)) :
    sympFunctional4 (exteriorPower.ιMulti ℤ 2 v) =
      (v 0 0 * v 1 1 - v 0 1 * v 1 0) + (v 0 2 * v 1 3 - v 0 3 * v 1 2) := by
  simp only [sympFunctional4, map_add, LinearMap.add_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.proj_apply]

private def basisPair01 : Fin 2 → (Fin 4 → ℤ) := ![Pi.single 0 1, Pi.single 1 1]

private noncomputable def sympChartHom4 :
    ChartAlgebra ℤ (wedgeSingleton (A := ℤ) basisPair01) →ₐ[ℤ] ℤ :=
  (ChartAlgebra.homEquiv ℤ (wedgeSingleton (A := ℤ) basisPair01)).symm
    ⟨LinearMap.pi fun _ ↦ sympFunctional4, fun i ↦ by
      fin_cases i; ext j; fin_cases j
      rw [LinearMap.pi_apply, wedgeSingleton_apply, Pi.single_eq_same,
        sympFunctional4_apply_ιMulti]
      decide⟩

private noncomputable def pluckerQuadric01 :
    ChartAlgebra ℤ (wedgeSingleton (A := ℤ) basisPair01) :=
  let u := fun (y : Fin 2 → (Fin 4 → ℤ)) ↦
    ChartAlgebra.universalLinearMap ℤ (wedgeSingleton (A := ℤ) basisPair01)
      (exteriorPower.ιMulti ℤ 2 y) 0
  u ![Pi.single 2 1, Pi.single 3 1] -
    u ![Pi.single 0 1, Pi.single 2 1] * u ![Pi.single 1 1, Pi.single 3 1] +
    u ![Pi.single 0 1, Pi.single 3 1] * u ![Pi.single 1 1, Pi.single 2 1]

private theorem sympChartHom4_pluckerQuadric01 :
    sympChartHom4 pluckerQuadric01 = 1 := by
  simp only [pluckerQuadric01, map_add, map_sub, map_mul, sympChartHom4,
    ChartAlgebra.homEquiv_symm_apply_universalLinearMap, LinearMap.pi_apply,
    sympFunctional4_apply_ιMulti]
  decide

private theorem pluckerAlgHom_pluckerQuadric01 :
    ChartAlgebra.pluckerAlgHom (R := ℤ) basisPair01 pluckerQuadric01 = 0 := by
  simp only [pluckerQuadric01, map_add, map_sub, map_mul,
    ChartAlgebra.pluckerAlgHom_universalLinearMap_ιMulti, ChartAlgebra.transitionDet_def,
    Matrix.det_fin_two, ChartAlgebra.transitionMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h00 : ChartAlgebra.universalLinearMap ℤ basisPair01 (Pi.single 0 1) 0 = 1 :=
    congrFun (ChartAlgebra.universalLinearMap_apply_self ℤ basisPair01 0) 0
  have h01 : ChartAlgebra.universalLinearMap ℤ basisPair01 (Pi.single 0 1) 1 = 0 :=
    congrFun (ChartAlgebra.universalLinearMap_apply_self ℤ basisPair01 0) 1
  have h10 : ChartAlgebra.universalLinearMap ℤ basisPair01 (Pi.single 1 1) 0 = 0 :=
    congrFun (ChartAlgebra.universalLinearMap_apply_self ℤ basisPair01 1) 0
  have h11 : ChartAlgebra.universalLinearMap ℤ basisPair01 (Pi.single 1 1) 1 = 1 :=
    congrFun (ChartAlgebra.universalLinearMap_apply_self ℤ basisPair01 1) 1
  rw [h00, h01, h10, h11]; ring

/-- **Non-surjectivity witness for the Plücker closed immersion over `ℤ`**:
`schemePluckerHom ℤ (Fin 4 → ℤ) 2` is a closed immersion that is not surjective on underlying
points, because the Plücker quadric `u_{23} - u_{02} u_{13} + u_{03} u_{12}` vanishes identically
under `ChartAlgebra.pluckerAlgHom` on `Gr_ℤ(2, ℤ⁴)` while evaluating to `1` at the symplectic
bivector `e₀ ∧ e₁ + e₂ ∧ e₃`. -/
theorem not_surjective_schemePluckerHom_fin_four_int_two :
    ¬ Function.Surjective (schemePluckerHom ℤ (Fin 4 → ℤ) 2) := by
  intro hsurj
  let p₀ : Spec (.of ℤ) := ⟨⊥, Ideal.isPrime_bot⟩
  let u : Spec (.of (ChartAlgebra ℤ (wedgeSingleton (A := ℤ) basisPair01))) :=
    Spec.map (CommRingCat.ofHom sympChartHom4.toRingHom) p₀
  obtain ⟨y, hy⟩ := hsurj (chartι ℤ (wedgeSingleton (A := ℤ) basisPair01) u)
  let X := scheme ℤ (Fin 4 → ℤ) 2
  have hrange : Set.range (X.fromSpecResidueField y ≫ schemePluckerHom ℤ (Fin 4 → ℤ) 2) ⊆
      Set.range (chartι ℤ (wedgeSingleton (A := ℤ) basisPair01)) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.range_fromSpecResidueField, Set.image_singleton, Set.singleton_subset_iff, hy]
    exact ⟨u, rfl⟩
  let snd := IsOpenImmersion.lift (chartι ℤ (wedgeSingleton (A := ℤ) basisPair01))
    (X.fromSpecResidueField y ≫ schemePluckerHom ℤ (Fin 4 → ℤ) 2) hrange
  have hsnd : X.fromSpecResidueField y ≫ schemePluckerHom ℤ (Fin 4 → ℤ) 2 =
      snd ≫ chartι ℤ (wedgeSingleton (A := ℤ) basisPair01) :=
    (IsOpenImmersion.lift_fac _ _ hrange).symm
  let pb := isPullback_chartι_schemePluckerHom (R := ℤ) (M := Fin 4 → ℤ) (k := 2) basisPair01
  let l := pb.lift (X.fromSpecResidueField y) snd hsnd
  have hl_snd : l ≫
      Spec.map (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := ℤ) basisPair01).toRingHom) =
      snd := pb.lift_snd _ _ hsnd
  obtain ⟨pt⟩ := (inferInstance : Nonempty (Spec (X.residueField y)))
  have hy_pt : X.fromSpecResidueField y pt = y := by
    have hmem : X.fromSpecResidueField y pt ∈ Set.range (X.fromSpecResidueField y) := ⟨pt, rfl⟩
    rwa [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hmem
  have hsnd_pt : snd pt = u := by
    apply (chartι ℤ (wedgeSingleton (A := ℤ) basisPair01)).isOpenEmbedding.injective
    have h1 := congrArg (fun f : Spec (X.residueField y) ⟶ _ ↦ f pt) hsnd.symm
    change chartι ℤ (wedgeSingleton (A := ℤ) basisPair01) (snd pt) =
      schemePluckerHom ℤ (Fin 4 → ℤ) 2 (X.fromSpecResidueField y pt) at h1
    rw [hy_pt, hy] at h1
    exact h1
  have hl_pt : Spec.map
      (CommRingCat.ofHom (ChartAlgebra.pluckerAlgHom (R := ℤ) basisPair01).toRingHom) (l pt) = u :=
    (congrArg (fun f : Spec (X.residueField y) ⟶ _ ↦ f pt) hl_snd).trans hsnd_pt
  have hQ_mem : pluckerQuadric01 ∈ u.asIdeal := by
    rw [← hl_pt]
    change ChartAlgebra.pluckerAlgHom (R := ℤ) basisPair01 pluckerQuadric01 ∈ (l pt).asIdeal
    rw [pluckerAlgHom_pluckerQuadric01]; exact (l pt).asIdeal.zero_mem
  have hQ_notMem : pluckerQuadric01 ∉ u.asIdeal := by
    change sympChartHom4 pluckerQuadric01 ∉ (⊥ : Ideal ℤ)
    rw [sympChartHom4_pluckerQuadric01, Ideal.mem_bot]; exact one_ne_zero
  exact hQ_notMem hQ_mem

/-- **Non-isomorphism witness for the Plücker closed immersion over `ℤ`**:
`schemePluckerHom ℤ (Fin 4 → ℤ) 2` is not an isomorphism of schemes. -/
theorem not_isIso_schemePluckerHom_fin_four_int_two :
    ¬ IsIso (schemePluckerHom ℤ (Fin 4 → ℤ) 2) := fun _ ↦
  not_surjective_schemePluckerHom_fin_four_int_two
    (Scheme.Hom.surjective (schemePluckerHom ℤ (Fin 4 → ℤ) 2))

end IntWitnesses

end Module.Grassmannian
