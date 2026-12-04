module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Series
public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Volume
public import PaperLib.AlgebraicGeometry.Positivity.Volume
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Picard
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import PaperLib.AlgebraicGeometry.Variety.AffineProper

/-!
# Cartier Divisor Graded Linear Series, Valuative Chart Domination, and Local Vanishing

This module supplies the scheme-theoretic bridge between Picard line-bundle classes on a proper
variety $X$ over an arbitrary field $k$ and graded linear series in the function field $k(X)$:

1. **Zero-dimensional case**: On a $0$-dimensional proper variety $X$ over $k$, every Picard class
   is trivial, has finite $0$-th cohomology, and has constant volume ratio.
2. **Cartier divisor cover and graded linear series**: Every Picard class $a \in \mathrm{Pic}(X)$
   is represented by a Cartier divisor $D$ admitting a finite nonempty affine open cover
   $U_0, \dots, U_{r-1}$ with local equations $g_0, \dots, g_{r-1} \in k(X)^\times$ normalized so
   that $g_0 = 1$, identifying $\Gamma(X, \mathcal{O}_X(mD))$ with the graded linear series
   $W_m = \{ f \in k(X) \mid \forall i,\, g_i^m f \in \mathcal{O}_X(U_i) \}$.
3. **Valuative criterion chart domination**: Every valuation subring $V \subseteq k(X)$ containing
   $k$ contains $\mathcal{O}_X(U_i)$ for some chart $U_i$ of the cover.
4. **Local vanishing along closed subschemes**: If a section $s \in \Gamma(X, \mathcal{O}_X(D))$
   pulls back to $0$ on a closed subscheme $V(\mathcal{I}) \hookrightarrow X$, then on any affine
   open $U$ where $D|_U = \mathrm{div}(g)$, the local coordinate $a \in \mathcal{O}_X(U)$ with
   $a = g \cdot s$ lies in $\mathcal{I}(U)$.

## Main declarations

- `AlgebraicGeometry.CutkoskyProof.finiteCohomology_and_limit_of_varietyDim_eq_zero`,
  `exists_finrank_bound_of_varietyDim_eq_zero`: $0$-dimensional proper-variety volume limit and
  degree-$0$ section bound.
- `AlgebraicGeometry.CutkoskyProof.exists_cartierDivisor_affineCover`, `cartierSeries`,
  `isGradedLinearSeries_cartierSeries`, `globalSectionsCartierEquiv`: Cartier divisor affine covers
  and their associated graded linear series in $k(X)$.
- `AlgebraicGeometry.CutkoskyProof.finiteCohomology_pow_iff_finiteDimensional_cartierSeries`,
  `cohomologyFinrank_pow_eq_finrank_cartierSeries`: identification of $H^0(X, a^m)$ finiteness and
  dimension with `cartierSeries`.
- `AlgebraicGeometry.CutkoskyProof.exists_chart_range_le_valuationSubring`: valuative criterion
  chart domination on proper varieties.
- `AlgebraicGeometry.CutkoskyProof.pullbackGlobalSectionsLinearMap`,
  `mem_ideal_of_pullbackGlobalSections_eq_zero`, `vanishingIdeal_closure_fromSpec_ideal`,
  `range_subschemeι_vanishingIdeal_closure_fromSpec_ne_univ`: local vanishing along closed
  subschemes and prime-closure ideal restriction.
-/

public section

open AlgebraicGeometry CategoryTheory Filter MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass
open scoped ENNReal Topology

universe u

namespace AlgebraicGeometry.CutkoskyProof

noncomputable section

/-! ### Part A: Zero-Dimensional Proper Varieties -/

section DimZero

/-- Every Picard line-bundle class on a subsingleton integral scheme is trivial. -/
lemma lineBundleClass_eq_one_of_subsingleton {X : Scheme.{u}} [IsIntegral X]
    (hsub : Subsingleton X) (a : LineBundleClass X) : a = 1 := by
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨f, hf_loc⟩ := D.exists_isLocalEquationAt x₀
  obtain ⟨V, hxV, hf⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hf_loc
  have hVtop : V = ⊤ := Opens.ext (Set.eq_univ_of_forall fun x ↦ hsub.elim x x₀ ▸ hxV)
  subst hVtop
  have hD_top : D |_ (⊤ : X.Opens) = (Scheme.principalCartierDivisor X f) |_ (⊤ : X.Opens) :=
    hf.symm.trans (Scheme.principalCartierDivisor_restrict X f ⊤).symm
  have hD_eq : D = Scheme.principalCartierDivisor X f := by
    have hid : (homOfLE (le_rfl : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
      Subsingleton.elim _ _
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] at hD_top
    rw [hid, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
      ConcreteCategory.id_apply] at hD_top
    exact hD_top
  rw [hD_eq, Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor]

/-- On a $0$-dimensional proper variety over $k$, every Picard class has finite $0$-th cohomology
and convergent (in fact constant) volume ratio. -/
theorem finiteCohomology_and_limit_of_varietyDim_eq_zero (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k]
    (h0 : have : IsIntegral X := hX.toIsIntegral; X.varietyDim k = 0)
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    (∀ m : ℕ, FiniteCohomology k 0 (a ^ m)) ∧
      ∃ v : ℝ, Tendsto
        (fun m : ℕ ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ) *
          ((X.varietyDim k).factorial : ℝ) / ((m : ℝ) ^ (X.varietyDim k)))
        atTop (𝓝 v) := by
  let _ : IsIntegral X := hX.toIsIntegral
  have hsub : Subsingleton X := (Scheme.varietyDim_eq_zero_iff_subsingleton k).mp h0
  have hQA : X.IsQuasiAffine :=
    ((Scheme.isProper_and_isQuasiAffine_iff_subsingleton (K := k)).mpr hsub).2
  have ha1 : a = 1 := lineBundleClass_eq_one_of_subsingleton hsub a
  have hfin1 : FiniteCohomology k 0 (1 : LineBundleClass X) := by
    rw [← LineBundleClass.mk_trivial, finiteCohomology_zero_mk_iff]
    let _ : Algebra k Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections k X).toAlgebra
    have hfinΓ : Module.Finite k Γ(X, ⊤) :=
      Scheme.moduleFinite_globalSections_of_isProper_of_isQuasiAffine k rfl
    let eIso := InvertibleSheaf.trivialObjIsoUnit X
    let eLin : Γ((InvertibleSheaf.trivial X).obj, ⊤) ≃ₗ[k] Γ(X, ⊤) :=
      { toFun := fun s ↦ (eIso.hom.app ⊤ s : Γ(X, ⊤))
        invFun := fun r ↦ eIso.inv.app ⊤ r
        left_inv := fun s ↦ by
          change (eIso.hom.app ⊤ ≫ eIso.inv.app ⊤) s = s
          rw [← Scheme.Modules.Hom.comp_app, eIso.hom_inv_id, Scheme.Modules.Hom.id_app]
          rfl
        right_inv := fun r ↦ by
          change (eIso.inv.app ⊤ ≫ eIso.hom.app ⊤) r = r
          rw [← Scheme.Modules.Hom.comp_app, eIso.inv_hom_id, Scheme.Modules.Hom.id_app]
          rfl
        map_add' := fun s₁ s₂ ↦ map_add (eIso.hom.app ⊤).hom s₁ s₂
        map_smul' := fun c s ↦ by
          rw [Scheme.Modules.base_smul_globalSections, RingHom.id_apply]
          exact eIso.hom.app_smul (Scheme.Modules.baseRingToGlobalSections k X c) s }
    exact Module.Finite.equiv eLin.symm
  refine ⟨fun m ↦ ?_, (cohomologyFinrank k 0 (1 : LineBundleClass X) : ℝ), ?_⟩
  · rw [ha1, one_pow]
    exact hfin1
  · have hfun :
        (fun m : ℕ ↦ (cohomologyFinrank k 0 (a ^ m) : ℝ) *
          ((X.varietyDim k).factorial : ℝ) / ((m : ℝ) ^ (X.varietyDim k))) =
        fun _ : ℕ ↦ (cohomologyFinrank k 0 (1 : LineBundleClass X) : ℝ) := by
      ext m
      rw [ha1, one_pow, h0]
      simp
    rw [hfun]
    exact tendsto_const_nhds

/-- Universal polynomial bound (degree $0$) on $h^0(X, a^m)$ for a $0$-dimensional proper variety.
-/
theorem exists_finrank_bound_of_varietyDim_eq_zero (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k]
    (h0 : have : IsIntegral X := hX.toIsIntegral; X.varietyDim k = 0)
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (cohomologyFinrank k 0 (a ^ m) : ℝ) ≤ C * ((m : ℝ) + 1) ^ (X.varietyDim k) := by
  let _ : IsIntegral X := hX.toIsIntegral
  have hsub : Subsingleton X := (Scheme.varietyDim_eq_zero_iff_subsingleton k).mp h0
  have ha1 : a = 1 := lineBundleClass_eq_one_of_subsingleton hsub a
  refine ⟨(cohomologyFinrank k 0 (1 : LineBundleClass X) : ℝ), Nat.cast_nonneg _, fun m ↦ ?_⟩
  rw [ha1, one_pow, h0, pow_zero, mul_one]

end DimZero

/-! ### Part B: Cartier Divisor Affine Cover and Graded Linear Series -/

section CartierCover

/-- For any Picard line-bundle class `a` on a proper variety `X` over `k`, there exist a Cartier
divisor `D` representing `a` and a finite nonempty affine open cover `U : Fin r → X.affineOpens`
carrying local equations `g : Fin r → X.functionFieldˣ` normalized so that `g ⟨0, hr⟩ = 1`. -/
theorem exists_cartierDivisor_affineCover (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k]
    (a : LineBundleClass X) :
    have : IsIntegral X := hX.toIsIntegral
    ∃ (D : Scheme.CartierDivisor X) (r : ℕ) (hr : 0 < r)
      (U : Fin r → X.affineOpens) (g : Fin r → X.functionFieldˣ),
      D.toLineBundleClass = a ∧
      (∀ i : Fin r, Nonempty (U i).1) ∧
      (∀ x : X, ∃ i : Fin r, x ∈ (U i).1) ∧
      g ⟨0, hr⟩ = 1 ∧
      ∀ (i : Fin r) (_ : Nonempty (U i).1),
        Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g i)) = D |_ (U i).1 := by
  let _ : IsIntegral X := hX.toIsIntegral
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨D₀, hD₀⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective a
  have hpt : ∀ x : X, ∃ (U : X.affineOpens) (f : X.functionFieldˣ),
      x ∈ U.1 ∧ ∀ (_ : Nonempty U.1),
        Scheme.rationalUnitClass X U.1 (Additive.ofMul f) = D₀ |_ U.1 := by
    intro x
    obtain ⟨f, hf_loc⟩ := D₀.exists_isLocalEquationAt x
    obtain ⟨V, hxV, hf⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hf_loc
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
    refine ⟨⟨U, hU⟩, f, hxU, fun _ ↦ ?_⟩
    have _ : Nonempty V := ⟨⟨x, hxV⟩⟩
    exact Scheme.CartierDivisor.rationalUnitClass_eq_of_le hUV hf
  choose Ux fx hxUx hfx using hpt
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((Ux x).1 : Set X))
    (fun x ↦ (Ux x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxUx x⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ : Nonempty X := inferInstance
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀))
    exact ⟨y, hy⟩
  let r : ℕ := s.card
  have hr : 0 < r := Finset.Nonempty.card_pos hs_ne
  let e : Fin r ≃ s := s.equivFin.symm
  let U : Fin r → X.affineOpens := fun i ↦ Ux (e i).1
  let g₀ : Fin r → X.functionFieldˣ := fun i ↦ fx (e i).1
  have hU_ne : ∀ i : Fin r, Nonempty (U i).1 := fun i ↦ ⟨⟨(e i).1, hxUx (e i).1⟩⟩
  have hcover : ∀ x : X, ∃ i : Fin r, x ∈ (U i).1 := fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    have hxy' : x ∈ (Ux y).1 := hxy
    simpa only [U, Equiv.apply_symm_apply] using hxy'
  let f₀ : X.functionFieldˣ := g₀ ⟨0, hr⟩
  let D : Scheme.CartierDivisor X := D₀ - Scheme.principalCartierDivisor X f₀
  let g : Fin r → X.functionFieldˣ := fun i ↦ g₀ i * f₀⁻¹
  refine ⟨D, r, hr, U, g, ?_, hU_ne, hcover, mul_inv_cancel f₀, fun i hi ↦ ?_⟩
  · dsimp only [D]
    rw [sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
      Scheme.CartierDivisor.toLineBundleClass_neg,
      Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, inv_one, mul_one, hD₀]
  · have h1 : Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g₀ i)) = D₀ |_ (U i).1 :=
      hfx (e i).1 hi
    have h2 : Scheme.rationalUnitClass X (U i).1 (Additive.ofMul f₀) =
        (Scheme.principalCartierDivisor X f₀) |_ (U i).1 :=
      (Scheme.principalCartierDivisor_restrict X f₀ (U i).1).symm
    calc Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g i))
        = Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g₀ i) - Additive.ofMul f₀) := by
          rw [sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul]
      _ = D₀ |_ (U i).1 - (Scheme.principalCartierDivisor X f₀) |_ (U i).1 := by
          rw [map_sub, h1, h2]
      _ = D |_ (U i).1 := by
          simp only [D, TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub]

/-- The graded linear series in `X.functionField` cut out by local equations `g` on a finite family
of nonempty affine opens `U`: `W m = { f ∈ k(X) | ∀ i, g_i^m * f ∈ Γ(X, U_i) }`. -/
def cartierSeries (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
    {r : ℕ} (U : Fin r → X.affineOpens) (hU_ne : ∀ i : Fin r, Nonempty (U i).1)
    (g : Fin r → X.functionFieldˣ) (m : ℕ) : Submodule k X.functionField where
  carrier := {f : X.functionField |
    ∀ i : Fin r,
      have : Nonempty (U i).1 := hU_ne i
      (g i : X.functionField) ^ m * f ∈ (X.germToFunctionField (U i).1).hom.range}
  zero_mem' := fun i ↦ by
    let _ : Nonempty (U i).1 := hU_ne i
    rw [mul_zero]
    exact Subring.zero_mem _
  add_mem' := fun {f₁ f₂} hf₁ hf₂ i ↦ by
    let _ : Nonempty (U i).1 := hU_ne i
    rw [mul_add]
    exact Subring.add_mem _ (hf₁ i) (hf₂ i)
  smul_mem' := fun c {f} hf i ↦ by
    let _ : Nonempty (U i).1 := hU_ne i
    rw [Algebra.smul_def, mul_left_comm]
    refine Subring.mul_mem _ ?_ (hf i)
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_eq_comp_appLE k X (U i).1]
    exact RingHom.mem_range_self _ _

/-- Membership characterization for `cartierSeries`. -/
theorem mem_cartierSeries_iff {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] {r : ℕ} {U : Fin r → X.affineOpens}
    {hU_ne : ∀ i : Fin r, Nonempty (U i).1} {g : Fin r → X.functionFieldˣ}
    {m : ℕ} {f : X.functionField} :
    f ∈ cartierSeries k U hU_ne g m ↔
      ∀ i : Fin r,
        have : Nonempty (U i).1 := hU_ne i
        (g i : X.functionField) ^ m * f ∈ (X.germToFunctionField (U i).1).hom.range :=
  Iff.rfl

/-- `cartierSeries` forms a graded linear series in `X.functionField` over `k`. -/
instance isGradedLinearSeries_cartierSeries (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] {r : ℕ} (U : Fin r → X.affineOpens)
    (hU_ne : ∀ i : Fin r, Nonempty (U i).1) (g : Fin r → X.functionFieldˣ) :
    IsGradedLinearSeries (cartierSeries k U hU_ne g) where
  one_mem_zero := fun i ↦ by
    let _ : Nonempty (U i).1 := hU_ne i
    rw [pow_zero, one_mul]
    exact Subring.one_mem _
  mul_mem := fun {m₁ m₂ f₁ f₂} hf₁ hf₂ i ↦ by
    let _ : Nonempty (U i).1 := hU_ne i
    have hmul : (g i : X.functionField) ^ (m₁ + m₂) * (f₁ * f₂) =
        ((g i : X.functionField) ^ m₁ * f₁) * ((g i : X.functionField) ^ m₂ * f₂) := by
      rw [pow_add]; ring
    rw [hmul]
    exact Subring.mul_mem _ (hf₁ i) (hf₂ i)

/-- Taking the `m`-th power of a local equation gives a local equation for `m • D`. -/
lemma rationalUnitClass_nsmul_eq {X : Scheme.{u}} [IsIntegral X] {D : Scheme.CartierDivisor X}
    {V : X.Opens} [Nonempty V] {f : X.functionFieldˣ}
    (hf : Scheme.rationalUnitClass X V (Additive.ofMul f) = D |_ V) (m : ℕ) :
    Scheme.rationalUnitClass X V (Additive.ofMul (f ^ m)) = (m • D) |_ V := by
  have hpow : Additive.ofMul (f ^ m) = m • Additive.ofMul f := by
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ, ofMul_mul, ih, add_nsmul, one_nsmul]
  rw [hpow, map_nsmul, hf]
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_nsmul]

/-- The `k`-linear equivalence identifying `Γ((m • D).sheaf, ⊤)` with `cartierSeries k U hU_ne g m`.
-/
def globalSectionsCartierEquiv (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] {D : Scheme.CartierDivisor X} {r : ℕ}
    (U : Fin r → X.affineOpens) (hU_ne : ∀ i : Fin r, Nonempty (U i).1)
    (hcover : ∀ x : X, ∃ i : Fin r, x ∈ (U i).1)
    (g : Fin r → X.functionFieldˣ)
    (hg : ∀ (i : Fin r) (_ : Nonempty (U i).1),
      Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g i)) = D |_ (U i).1)
    (m : ℕ) :
    Γ((m • D).sheaf, ⊤) ≃ₗ[k] cartierSeries k U hU_ne g m := by
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  let toFun : Γ((m • D).sheaf, ⊤) → cartierSeries k U hU_ne g m := fun s ↦
    ⟨Scheme.globalRationalFunctionsEquivFunctionField (k := k) ((m • D).sheafι.app ⊤ s), by
      intro i
      let _ : Nonempty (U i).1 := hU_ne i
      have hs_mem : (m • D).sheafι.app ⊤ s ∈ (m • D).sections ⊤ :=
        (m • D).sheafι_app_mem ⊤ s
      have hsU : (Scheme.rationalFunctions X).presheaf.map (homOfLE le_top).op
          ((m • D).sheafι.app ⊤ s) ∈ (m • D).sections (U i).1 :=
        Scheme.CartierDivisor.sections_map (homOfLE le_top) hs_mem
      obtain ⟨a, ha⟩ := (Scheme.CartierDivisor.mem_sections_iff_of_rationalUnitClass_eq le_rfl
        (rationalUnitClass_nsmul_eq (hg i (hU_ne i)) m)).mp hsU
      refine ⟨a, ?_⟩
      rw [ha, Scheme.rationalFunctionsEquiv_map,
        Scheme.globalRationalFunctionsEquivFunctionField_apply]
      simp⟩
  let invFun : cartierSeries k U hU_ne g m → Γ((m • D).sheaf, ⊤) := fun f ↦
    Scheme.CartierDivisor.sectionMk
      ((Scheme.globalRationalFunctionsEquivFunctionField (k := k)).symm f.1) (by
        refine Scheme.CartierDivisor.mem_sections_iff_exists.mpr fun x _ ↦ ?_
        obtain ⟨i, hxi⟩ := hcover x
        let _ : Nonempty (U i).1 := hU_ne i
        refine ⟨g i ^ m, Scheme.CartierDivisor.isLocalEquationAt_of_rationalUnitClass_eq
          (rationalUnitClass_nsmul_eq (hg i (hU_ne i)) m) hxi, ?_⟩
        obtain ⟨a, ha⟩ := f.2 i
        refine ⟨X.presheaf.germ (U i).1 x hxi a, ?_⟩
        rw [X.algebraMap_germ_eq_germToFunctionField hxi a]
        have hval : Scheme.rationalFunctionsEquiv ⊤
            ((Scheme.globalRationalFunctionsEquivFunctionField (k := k)).symm f.1) = f.1 := by
          simpa only [Scheme.globalRationalFunctionsEquivFunctionField_apply] using
            (Scheme.globalRationalFunctionsEquivFunctionField (k := k)).apply_symm_apply f.1
        rw [hval]
        simpa only [Units.val_pow_eq_pow_val] using ha)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun s ↦ by
        apply (m • D).sheafι_app_injective ⊤
        dsimp only [invFun, toFun]
        rw [Scheme.CartierDivisor.sheafι_app_sectionMk]
        exact (Scheme.globalRationalFunctionsEquivFunctionField (k := k)).symm_apply_apply _
      right_inv := fun f ↦ Subtype.ext <| by
        dsimp only [toFun, invFun]
        rw [Scheme.CartierDivisor.sheafι_app_sectionMk]
        exact (Scheme.globalRationalFunctionsEquivFunctionField (k := k)).apply_symm_apply f.1
      map_add' := fun s₁ s₂ ↦ Subtype.ext <| by
        dsimp only [toFun]
        rw [map_add, map_add]
        rfl
      map_smul' := fun c s ↦ Subtype.ext <| by
        dsimp only [toFun]
        rw [Scheme.Modules.base_smul_globalSections, (m • D).sheafι.app_smul,
          ← Scheme.Modules.base_smul_globalSections, map_smul]
        rfl }

/-- Evaluating `globalSectionsCartierEquiv` in `X.functionField` sends a global section `s` of
`(m • D).sheaf` to `Scheme.rationalFunctionsEquiv ⊤ ((m • D).sheafι.app ⊤ s)`. -/
@[simp]
lemma globalSectionsCartierEquiv_apply_val (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] {D : Scheme.CartierDivisor X} {r : ℕ}
    (U : Fin r → X.affineOpens) (hU_ne : ∀ i : Fin r, Nonempty (U i).1)
    (hcover : ∀ x : X, ∃ i : Fin r, x ∈ (U i).1)
    (g : Fin r → X.functionFieldˣ)
    (hg : ∀ (i : Fin r) (_ : Nonempty (U i).1),
      Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g i)) = D |_ (U i).1)
    (m : ℕ) (s : Γ((m • D).sheaf, ⊤)) :
    have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
    (globalSectionsCartierEquiv k U hU_ne hcover g hg m s : X.functionField) =
      Scheme.rationalFunctionsEquiv ⊤ ((m • D).sheafι.app ⊤ s) := by
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  change Scheme.globalRationalFunctionsEquivFunctionField (k := k) ((m • D).sheafι.app ⊤ s) = _
  exact Scheme.globalRationalFunctionsEquivFunctionField_apply _

/-- The `m`-th power of `D.toLineBundleClass` equals `LineBundleClass.mk (m • D).toInvertibleSheaf`.
-/
lemma toLineBundleClass_pow_eq_mk_nsmul {X : Scheme.{u}} [IsIntegral X]
    (D : Scheme.CartierDivisor X) (m : ℕ) :
    D.toLineBundleClass ^ m = LineBundleClass.mk (m • D).toInvertibleSheaf := by
  have h1 : (m • D).toLineBundleClass = D.toLineBundleClass ^ m := by
    apply Additive.ofMul.injective
    rw [← Scheme.CartierDivisor.toLineBundleClassHom_apply, map_nsmul,
      Scheme.CartierDivisor.toLineBundleClassHom_apply]
    rfl
  have h2 : (m • D).toLineBundleClass = LineBundleClass.mk (m • D).toInvertibleSheaf :=
    Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mpr
      ⟨by rw [Scheme.CartierDivisor.toInvertibleSheaf_obj]⟩
  exact h1.symm.trans h2

/-- Finite $0$-th cohomology of $a^m$ is equivalent to finite-dimensionality of `cartierSeries`. -/
lemma finiteCohomology_pow_iff_finiteDimensional_cartierSeries (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
    {D : Scheme.CartierDivisor X} {a : LineBundleClass X} (hDa : D.toLineBundleClass = a)
    {r : ℕ} (U : Fin r → X.affineOpens) (hU_ne : ∀ i : Fin r, Nonempty (U i).1)
    (hcover : ∀ x : X, ∃ i : Fin r, x ∈ (U i).1) (g : Fin r → X.functionFieldˣ)
    (hg : ∀ (i : Fin r) (_ : Nonempty (U i).1),
      Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g i)) = D |_ (U i).1)
    (m : ℕ) :
    FiniteCohomology k 0 (a ^ m) ↔ FiniteDimensional k (cartierSeries k U hU_ne g m) := by
  rw [← hDa, toLineBundleClass_pow_eq_mk_nsmul, finiteCohomology_zero_mk_iff,
    Scheme.CartierDivisor.toInvertibleSheaf_obj]
  exact Module.Finite.equiv_iff (globalSectionsCartierEquiv k U hU_ne hcover g hg m)

/-- The $0$-th cohomology dimension of $a^m$ equals the $k$-dimension of `cartierSeries`. -/
lemma cohomologyFinrank_pow_eq_finrank_cartierSeries (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
    {D : Scheme.CartierDivisor X} {a : LineBundleClass X} (hDa : D.toLineBundleClass = a)
    {r : ℕ} (U : Fin r → X.affineOpens) (hU_ne : ∀ i : Fin r, Nonempty (U i).1)
    (hcover : ∀ x : X, ∃ i : Fin r, x ∈ (U i).1) (g : Fin r → X.functionFieldˣ)
    (hg : ∀ (i : Fin r) (_ : Nonempty (U i).1),
      Scheme.rationalUnitClass X (U i).1 (Additive.ofMul (g i)) = D |_ (U i).1)
    (m : ℕ) :
    cohomologyFinrank k 0 (a ^ m) = Module.finrank k (cartierSeries k U hU_ne g m) := by
  rw [← hDa, toLineBundleClass_pow_eq_mk_nsmul,
    cohomologyFinrank_zero_mk_eq_finrank_globalSections,
    Scheme.CartierDivisor.toInvertibleSheaf_obj]
  exact (globalSectionsCartierEquiv k U hU_ne hcover g hg m).finrank_eq

end CartierCover

/-! ### Part C: Valuative Criterion Chart Domination -/

section ValuativeDomination

/-- On a proper variety `X` over `k`, every valuation subring `V` of `X.functionField` containing
`k` contains the image of `Γ(X, U i)` for some chart `U i` of any affine open cover. -/
theorem exists_chart_range_le_valuationSubring (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))] [hX : X.IsProperVarietyOver k]
    {r : ℕ} (U : Fin r → X.affineOpens) (hU_ne : ∀ i : Fin r, Nonempty (U i).1)
    (hcover : ∀ x : X, ∃ i : Fin r, x ∈ (U i).1)
    (V : ValuationSubring X.functionField)
    (hk : ∀ c : k, algebraMap k X.functionField c ∈ V) :
    ∃ i : Fin r, have := hU_ne i; (X.germToFunctionField (U i).1).hom.range ≤ V.toSubring := by
  have hvc : ValuativeCriterion (X ↘ Spec (.of k)) :=
    (IsProper.eq_valuativeCriterion ▸ hX.toIsProper).1.1.1
  let algV : k →+* V := (algebraMap k X.functionField).codRestrict V.toSubring hk
  let S : ValuativeCommSq (X ↘ Spec (.of k)) :=
    { R := V
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := Spec.map (CommRingCat.ofHom algV)
      commSq := ⟨by
        rw [X.fromSpecStalk_genericPoint_comp_over (k := k), ← Spec.map_comp]
        congr 1⟩ }
  obtain ⟨⟨⟨l, hlK, -⟩, -⟩⟩ := hvc S
  let x : X := l (IsLocalRing.closedPoint V)
  have hmem_stalk : ∀ a : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField a ∈ V := by
    intro a
    have hg :
        Spec.map (CommRingCat.ofHom
            (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ X.fromSpecStalk x =
          X.fromSpecStalk (genericPoint X) :=
      X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
    have hspec :
        Spec.map (Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom
            (algebraMap V X.functionField)) =
          Spec.map (CommRingCat.ofHom
            (algebraMap (X.presheaf.stalk x) X.functionField)) := by
      rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc]
      dsimp only [x]
      rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hlK, hg]
    have hmap :
        Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap V X.functionField) =
          CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) :=
      Spec.map_injective hspec
    have ha : algebraMap V X.functionField (Scheme.stalkClosedPointTo l a) =
        algebraMap (X.presheaf.stalk x) X.functionField a := by
      simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] using
        congrArg (fun g : X.presheaf.stalk x →+* X.functionField ↦ g a)
          (CommRingCat.hom_ext_iff.mp hmap)
    rw [← ha, ValuationSubring.algebraMap_apply]
    exact (Scheme.stalkClosedPointTo l a).property
  obtain ⟨i, hxi⟩ := hcover x
  let _ : Nonempty (U i).1 := hU_ne i
  refine ⟨i, ?_⟩
  intro _ y hy
  obtain ⟨b, rfl⟩ := hy
  rw [← X.algebraMap_germ_eq_germToFunctionField hxi b]
  exact hmem_stalk (X.presheaf.germ (U i).1 x hxi b)

end ValuativeDomination

/-! ### Part D: Pullback Linear Map, Local Vanishing, and Vanishing Ideal of Prime Closures -/

section LocalVanishing

/-- Pulling back global sections along a `k`-morphism of schemes is `k`-linear. -/
def pullbackGlobalSectionsLinearMap (k : Type u) [Field k] {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    (f : Z ⟶ X) [f.IsOver (Spec (.of k))] (M : X.Modules) :
    Γ(M, ⊤) →ₗ[k] Γ((Scheme.Modules.pullback f).obj M, ⊤) := by
  have htop : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : X.Opens) := fun _ _ ↦ trivial
  refine
    { toFun := f.pullbackSectionsLE M ⊤ ⊤ htop
      map_add' := map_add _
      map_smul' := fun c s ↦ ?_ }
  rw [Scheme.Modules.base_smul_globalSections, map_smulₛₗ, RingHom.id_apply,
    Scheme.Modules.base_smul_globalSections]
  have hbase : f.appLE ⊤ ⊤ htop (Scheme.Modules.baseRingToGlobalSections k X c) =
      Scheme.Modules.baseRingToGlobalSections k Z c := by
    have h1 := Scheme.Modules.app_baseRingToStructurePresheaf k f ⊤ c
    rw [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.ofHom_apply] at h1
    have h3 : Z.presheaf.map (homOfLE htop).op
        ((Z.baseRingToStructurePresheaf k).app (op (f ⁻¹ᵁ ⊤)) c) =
        Scheme.Modules.baseRingToGlobalSections k Z c := by
      rw [Scheme.baseRingToStructurePresheaf_app]
      have heq : (f ⁻¹ᵁ (⊤ : X.Opens)).leTop.op ≫ (homOfLE htop).op =
          𝟙 (op (⊤ : Z.Opens)) := Subsingleton.elim _ _
      change Z.presheaf.map (homOfLE htop).op
        (Z.presheaf.map (f ⁻¹ᵁ (⊤ : X.Opens)).leTop.op
          (Scheme.Modules.baseRingToGlobalSections k Z c)) = _
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, heq,
        CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    calc f.appLE ⊤ ⊤ htop (Scheme.Modules.baseRingToGlobalSections k X c)
        = Z.presheaf.map (homOfLE htop).op
            (f.app ⊤ (Scheme.Modules.baseRingToGlobalSections k X c)) := rfl
      _ = Z.presheaf.map (homOfLE htop).op
            ((Z.baseRingToStructurePresheaf k).app (op (f ⁻¹ᵁ ⊤)) c) := by rw [h1]
      _ = Scheme.Modules.baseRingToGlobalSections k Z c := h3
  rw [hbase]

/-- Evaluation formula for `pullbackGlobalSectionsLinearMap`. -/
theorem pullbackGlobalSectionsLinearMap_apply (k : Type u) [Field k] {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    (f : Z ⟶ X) [f.IsOver (Spec (.of k))] (M : X.Modules) (s : Γ(M, ⊤)) :
    pullbackGlobalSectionsLinearMap k f M s =
      f.pullbackSectionsLE M ⊤ ⊤ (fun _ _ ↦ trivial) s := by
  rfl

/-- **Local vanishing along a closed subscheme**: if a global section `s` of `𝒪_X(D)` pulls back to
`0` along `I.subschemeι`, and on a nonempty affine open `U` the divisor `D` has local equation `g`,
then the regular function `a ∈ Γ(X, U)` representing `g * s` lies in `I.ideal U`. -/
theorem mem_ideal_of_pullbackGlobalSections_eq_zero {X : Scheme.{u}} [IsIntegral X]
    (D : Scheme.CartierDivisor X) (U : X.affineOpens) [Nonempty U.1]
    (g : X.functionFieldˣ)
    (hf : Scheme.rationalUnitClass X U.1 (Additive.ofMul g) = D |_ U.1)
    (I : X.IdealSheafData) (s : Γ(D.sheaf, ⊤)) (a : Γ(X, U.1))
    (ha : have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
      X.germToFunctionField U.1 a =
        (g : X.functionField) * Scheme.rationalFunctionsEquiv ⊤ (D.sheafι.app ⊤ s))
    (hzero : I.subschemeι.pullbackSectionsLE D.sheaf ⊤ ⊤ (fun _ _ ↦ trivial) s = 0) :
    a ∈ I.ideal U := by
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  let sU : Γ(D.sheaf, U.1) := D.sheaf.presheaf.map (homOfLE le_top).op s
  let aUnit : Γ(𝟙_ X.Modules, U.1) :=
    Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) a
  let E : Scheme.CartierDivisor X := Scheme.principalCartierDivisor X g
  have hDE : D |_ U.1 = E |_ U.1 :=
    hf.symm.trans (Scheme.principalCartierDivisor_restrict X g U.1).symm
  let natIso :
      SheafOfModules.overFunctor X.ringCatSheaf U.1 ⋙ (Scheme.Modules.overEquiv U.1).functor ≅
        Scheme.Modules.pullback U.1.ι :=
    Scheme.Modules.overFunctorEquiv U.1 ≪≫ Scheme.Modules.restrictFunctorIsoPullback U.1.ι
  let eOver : D.sheaf.over U.1 ≅ E.sheaf.over U.1 :=
    Scheme.CartierDivisor.sheafOverIsoOfRestrictEq D E U.1 hDE
  let φ : (Scheme.Modules.pullback U.1.ι).obj D.sheaf ≅
      (Scheme.Modules.pullback U.1.ι).obj E.sheaf :=
    (natIso.app D.sheaf).symm ≪≫ (Scheme.Modules.overEquiv U.1).functor.mapIso eOver ≪≫
      natIso.app E.sheaf
  have hφ_ι : φ.hom ≫ (Scheme.Modules.pullback U.1.ι).map E.sheafι =
      (Scheme.Modules.pullback U.1.ι).map D.sheafι := by
    have hnatE : (Scheme.Modules.overEquiv U.1).functor.map (E.sheafι.over U.1) ≫
        natIso.hom.app (Scheme.rationalFunctions X) =
        natIso.hom.app E.sheaf ≫ (Scheme.Modules.pullback U.1.ι).map E.sheafι :=
      natIso.hom.naturality E.sheafι
    have hnatD : (Scheme.Modules.overEquiv U.1).functor.map (D.sheafι.over U.1) ≫
        natIso.hom.app (Scheme.rationalFunctions X) =
        natIso.hom.app D.sheaf ≫ (Scheme.Modules.pullback U.1.ι).map D.sheafι :=
      natIso.hom.naturality D.sheafι
    have hinv_hom : natIso.inv.app D.sheaf ≫ natIso.hom.app D.sheaf = 𝟙 _ :=
      congrArg (fun t ↦ t.app D.sheaf) natIso.inv_hom_id
    calc φ.hom ≫ (Scheme.Modules.pullback U.1.ι).map E.sheafι
        = natIso.inv.app D.sheaf ≫
            (Scheme.Modules.overEquiv U.1).functor.map eOver.hom ≫
            (natIso.hom.app E.sheaf ≫ (Scheme.Modules.pullback U.1.ι).map E.sheafι) := by
          simp only [φ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
          rfl
      _ = natIso.inv.app D.sheaf ≫
            (Scheme.Modules.overEquiv U.1).functor.map eOver.hom ≫
            (Scheme.Modules.overEquiv U.1).functor.map (E.sheafι.over U.1) ≫
            natIso.hom.app (Scheme.rationalFunctions X) := by
          rw [← hnatE]
      _ = natIso.inv.app D.sheaf ≫
            (Scheme.Modules.overEquiv U.1).functor.map (eOver.hom ≫ E.sheafι.over U.1) ≫
            natIso.hom.app (Scheme.rationalFunctions X) := by
          rw [Functor.map_comp, Category.assoc]
      _ = natIso.inv.app D.sheaf ≫
            (Scheme.Modules.overEquiv U.1).functor.map (D.sheafι.over U.1) ≫
            natIso.hom.app (Scheme.rationalFunctions X) := by
          rw [Scheme.CartierDivisor.sheafOverIsoOfRestrictEq_hom_ι]
      _ = natIso.inv.app D.sheaf ≫
            (natIso.hom.app D.sheaf ≫ (Scheme.Modules.pullback U.1.ι).map D.sheafι) := by
          rw [hnatD]
      _ = (Scheme.Modules.pullback U.1.ι).map D.sheafι := by
          rw [← Category.assoc, hinv_hom, Category.id_comp]
  let uIso : (𝟙_ X.Modules) ≅ E.sheaf :=
    Scheme.CartierDivisor.unitIsoSheafPrincipalCartierDivisor X g
  let uHom : (𝟙_ X.Modules) ⟶ E.sheaf := uIso.hom
  let ψ : (Scheme.Modules.pullback U.1.ι).obj (𝟙_ X.Modules) ≅
      (Scheme.Modules.pullback U.1.ι).obj D.sheaf :=
    (Scheme.Modules.pullback U.1.ι).mapIso uIso ≪≫ φ.symm
  have hψ_ι : ψ.hom ≫ (Scheme.Modules.pullback U.1.ι).map D.sheafι =
      (Scheme.Modules.pullback U.1.ι).map (uHom ≫ E.sheafι) := by
    have hφinv : φ.inv ≫ (Scheme.Modules.pullback U.1.ι).map D.sheafι =
        (Scheme.Modules.pullback U.1.ι).map E.sheafι := by
      rw [← hφ_ι, Iso.inv_hom_id_assoc]
    calc ψ.hom ≫ (Scheme.Modules.pullback U.1.ι).map D.sheafι
        = (Scheme.Modules.pullback U.1.ι).map uHom ≫
            (φ.inv ≫ (Scheme.Modules.pullback U.1.ι).map D.sheafι) := by
          simp only [ψ, uHom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      _ = (Scheme.Modules.pullback U.1.ι).map uHom ≫
            (Scheme.Modules.pullback U.1.ι).map E.sheafι := by rw [hφinv]
      _ = (Scheme.Modules.pullback U.1.ι).map (uHom ≫ E.sheafι) :=
          ((Scheme.Modules.pullback U.1.ι).map_comp uHom E.sheafι).symm
  have hι_top_inj :
      Function.Injective (((Scheme.Modules.pullback U.1.ι).map D.sheafι).app ⊤) := by
    intro x₁ x₂ hx
    obtain ⟨t₁, rfl⟩ := (Scheme.Modules.bijective_pullbackSectionsLE_ι D.sheaf U.1 ⊤ rfl).2 x₁
    obtain ⟨t₂, rfl⟩ := (Scheme.Modules.bijective_pullbackSectionsLE_ι D.sheaf U.1 ⊤ rfl).2 x₂
    rw [Scheme.Hom.pullbackSectionsLE_naturality, Scheme.Hom.pullbackSectionsLE_naturality] at hx
    have h1 := (Scheme.Modules.bijective_pullbackSectionsLE_ι
      (Scheme.rationalFunctions X) U.1 ⊤ rfl).1 hx
    rw [D.sheafι_app_injective U.1 h1]
  have hsec_eq :
      ψ.hom.app ⊤ (U.1.ι.pullbackSectionsLE (𝟙_ X.Modules) U.1 ⊤ (by simp) aUnit) =
        U.1.ι.pullbackSectionsLE D.sheaf U.1 ⊤ (by simp) sU := by
    apply hι_top_inj
    have hL : ((Scheme.Modules.pullback U.1.ι).map D.sheafι).app ⊤
        (ψ.hom.app ⊤ (U.1.ι.pullbackSectionsLE (𝟙_ X.Modules) U.1 ⊤ (by simp) aUnit)) =
        U.1.ι.pullbackSectionsLE (Scheme.rationalFunctions X) U.1 ⊤ (by simp)
          ((uHom ≫ E.sheafι).app U.1 aUnit) := by
      have hcomp := congrArg (fun f : (Scheme.Modules.pullback U.1.ι).obj (𝟙_ X.Modules) ⟶
          (Scheme.Modules.pullback U.1.ι).obj (Scheme.rationalFunctions X) ↦
          f.app ⊤ (U.1.ι.pullbackSectionsLE (𝟙_ X.Modules) U.1 ⊤ (by simp) aUnit)) hψ_ι
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hcomp
      exact hcomp.trans (Scheme.Hom.pullbackSectionsLE_naturality U.1.ι (𝟙_ X.Modules) U.1 ⊤
        (by simp) (uHom ≫ E.sheafι) aUnit)
    rw [hL, Scheme.Hom.pullbackSectionsLE_naturality]
    congr 1
    apply (Scheme.rationalFunctionsEquiv U.1).injective
    have hLHS : Scheme.rationalFunctionsEquiv U.1 ((uHom ≫ E.sheafι).app U.1 aUnit) =
        Scheme.rationalFunctionsEquiv ⊤ (D.sheafι.app ⊤ s) := by
      have hu_eq : uHom = Scheme.CartierDivisor.unitToSheafPrincipalCartierDivisor X g :=
        Scheme.CartierDivisor.unitIsoSheafPrincipalCartierDivisor_hom g
      have haUnit : aUnit = a := by
        dsimp only [aUnit]
        rw [Scheme.Modules.sectionsFunctor_ε]
        rfl
      have huapp : (uHom ≫ E.sheafι).app U.1 aUnit =
          Scheme.Modules.Hom.app (Scheme.rationalFunctionsMul X
            ((g⁻¹ : X.functionFieldˣ) : X.functionField)) U.1
            (Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) U.1 a) := by
        rw [hu_eq, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, haUnit]
        exact Scheme.CartierDivisor.unitToSheafPrincipalCartierDivisor_app g U.1 a
      rw [huapp, Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app,
        Scheme.rationalFunctionsEquiv_toRationalFunctions_app, ha, ← mul_assoc, Units.inv_mul,
        one_mul]
    have hRHS : Scheme.rationalFunctionsEquiv U.1 (D.sheafι.app U.1 sU) =
        Scheme.rationalFunctionsEquiv ⊤ (D.sheafι.app ⊤ s) := by
      have hnat := PresheafOfModules.naturality_apply D.sheafι.val (homOfLE (le_top : U.1 ≤ ⊤)).op s
      exact (congrArg (Scheme.rationalFunctionsEquiv U.1) hnat).trans
        (Scheme.rationalFunctionsEquiv_map (homOfLE (le_top : U.1 ≤ ⊤)) (D.sheafι.app ⊤ s))
    exact hLHS.trans hRHS.symm
  -- Pull back along `ιU := ι ∣_ U.1` and compare with `V.ι ≫ ι`.
  let ι := I.subschemeι
  let V : I.subscheme.Opens := ι ⁻¹ᵁ U.1
  let ιU : V.toScheme ⟶ U.1.toScheme := ι ∣_ U.1
  have hcomm : ιU ≫ U.1.ι = V.ι ≫ ι := morphismRestrict_ι ι U.1
  have htop_ιU : (⊤ : V.toScheme.Opens) ≤ ιU ⁻¹ᵁ (⊤ : U.1.toScheme.Opens) := fun _ _ ↦ trivial
  have htop_U : (⊤ : U.1.toScheme.Opens) ≤ U.1.ι ⁻¹ᵁ U.1 := by simp
  have htop_V : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have hVtop : V ≤ ι ⁻¹ᵁ (⊤ : X.Opens) := fun _ _ ↦ trivial
  have htop_ι : (⊤ : I.subscheme.Opens) ≤ ι ⁻¹ᵁ (⊤ : X.Opens) := fun _ _ ↦ trivial
  have hR_zero : ιU.pullbackSectionsLE ((Scheme.Modules.pullback U.1.ι).obj D.sheaf) ⊤ ⊤ htop_ιU
      (U.1.ι.pullbackSectionsLE D.sheaf U.1 ⊤ htop_U sU) = 0 := by
    have h1 := Scheme.Hom.pullbackSectionsLE_comp U.1.ι D.sheaf U.1 ιU ⊤ htop_U htop_ιU sU
    rw [← h1]
    have h2 := Scheme.Hom.pullbackSectionsLE_congr (ιU ≫ U.1.ι) D.sheaf U.1 ⊤
      (htop_ιU.trans (Set.preimage_mono htop_U)) hcomm sU
    have h3 := Scheme.Hom.pullbackSectionsLE_comp ι D.sheaf U.1 V.ι V le_rfl htop_V sU
    have h4 : ι.pullbackSectionsLE D.sheaf U.1 V le_rfl sU = 0 := by
      have hmap := Scheme.Hom.pullbackSectionsLE_map ι D.sheaf ⊤ V hVtop (homOfLE le_top) le_rfl s
      rw [hmap]
      have hres : ι.pullbackSectionsLE D.sheaf ⊤ V hVtop s =
          ((Scheme.Modules.pullback ι).obj D.sheaf).presheaf.map (homOfLE le_top).op
            (ι.pullbackSectionsLE D.sheaf ⊤ ⊤ htop_ι s) := by
        rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2
      rw [hres, hzero, map_zero]
    rw [h4, map_zero] at h3
    have h5 : (V.ι ≫ ι).pullbackSectionsLE D.sheaf U.1 ⊤
        (htop_V.trans (Set.preimage_mono (le_rfl : V ≤ ι ⁻¹ᵁ U.1))) sU = 0 := by
      have hinj :
          Function.Injective (((Scheme.Modules.pullbackComp V.ι ι).inv.app D.sheaf).app ⊤) :=
        ConcreteCategory.bijective_of_isIso _ |>.1
      exact hinj (h3.trans (map_zero _).symm)
    rw [h5] at h2
    have h6 : (ιU ≫ U.1.ι).pullbackSectionsLE D.sheaf U.1 ⊤
        (htop_ιU.trans (Set.preimage_mono htop_U)) sU = 0 := by
      have hinj : Function.Injective
          (((Scheme.Modules.pullbackCongr hcomm).hom.app D.sheaf).app ⊤) :=
        ConcreteCategory.bijective_of_isIso _ |>.1
      exact hinj (h2.trans (map_zero _).symm)
    rw [h6, map_zero]
  have hL_zero : ιU.pullbackSectionsLE ((Scheme.Modules.pullback U.1.ι).obj (𝟙_ X.Modules)) ⊤ ⊤
      htop_ιU (U.1.ι.pullbackSectionsLE (𝟙_ X.Modules) U.1 ⊤ htop_U aUnit) = 0 := by
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality ιU
      ((Scheme.Modules.pullback U.1.ι).obj (𝟙_ X.Modules)) ⊤ ⊤ htop_ιU ψ.hom
      (U.1.ι.pullbackSectionsLE (𝟙_ X.Modules) U.1 ⊤ htop_U aUnit)
    rw [hsec_eq, hR_zero] at hnat
    have hinj : Function.Injective (((Scheme.Modules.pullback ιU).map ψ.hom).app ⊤) :=
      ConcreteCategory.bijective_of_isIso _ |>.1
    exact hinj (hnat.trans (map_zero _).symm)
  have hcomp_a :=
    Scheme.Hom.pullbackSectionsLE_comp_hom U.1.ι (𝟙_ X.Modules) U.1 ιU ⊤ htop_U htop_ιU aUnit
  rw [hL_zero, map_zero] at hcomp_a
  have hcongr_a := Scheme.Hom.pullbackSectionsLE_congr (ιU ≫ U.1.ι) (𝟙_ X.Modules) U.1 ⊤
    (htop_ιU.trans (Set.preimage_mono htop_U)) hcomm aUnit
  rw [← hcomp_a, map_zero] at hcongr_a
  have hV_a := Scheme.Hom.pullbackSectionsLE_comp ι (𝟙_ X.Modules) U.1 V.ι V le_rfl htop_V aUnit
  have hV_zero : V.ι.pullbackSectionsLE ((Scheme.Modules.pullback ι).obj (𝟙_ X.Modules)) V ⊤ htop_V
      (ι.pullbackSectionsLE (𝟙_ X.Modules) U.1 V le_rfl aUnit) = 0 := by
    rw [← hV_a, ← hcongr_a, map_zero]
  have hι_a : ι.pullbackSectionsLE (𝟙_ X.Modules) U.1 V le_rfl aUnit = 0 :=
    (Scheme.Modules.bijective_pullbackSectionsLE_ι
      ((Scheme.Modules.pullback ι).obj (𝟙_ X.Modules)) V ⊤ rfl).1
      (hV_zero.trans (map_zero _).symm)
  dsimp only [V] at hι_a
  rw [Scheme.Hom.pullbackSectionsLE_self] at hι_a
  have happ0 : ι.app U.1 a = 0 := by
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε ι U.1 a
    change (Scheme.Modules.pullbackObjUnitIso ι).hom.app (ι ⁻¹ᵁ U.1)
      (ι.pullbackSections (𝟙_ X.Modules) U.1 aUnit) =
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (ι ⁻¹ᵁ U.1)) (ι.app U.1 a) at hε
    rw [hι_a, map_zero, Scheme.Modules.sectionsFunctor_ε] at hε
    exact hε.symm
  rw [← I.ker_subschemeι_app U]
  exact RingHom.mem_ker.mpr happ0

/-- On an affine open `U`, the vanishing ideal sheaf of `closure {U.2.fromSpec p}` restricts to `p`.
-/
theorem vanishingIdeal_closure_fromSpec_ideal {X : Scheme.{u}} (U : X.affineOpens)
    (p : PrimeSpectrum Γ(X, U.1)) :
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {U.2.fromSpec p}, isClosed_closure⟩).ideal U = p.asIdeal := by
  have hU : IsAffineOpen U.1 := U.2
  have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hpre : hU.fromSpec ⁻¹' closure ({hU.fromSpec p} : Set X) =
      closure ({(p : Spec Γ(X, U.1))} : Set (Spec Γ(X, U.1))) := by
    rw [hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      hU.fromSpec.continuous]
    congr 1
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hU.fromSpec.isOpenEmbedding.injective.eq_iff
  have h1 : PrimeSpectrum.vanishingIdeal
      (closure ({p} : Set (PrimeSpectrum Γ(X, U.1)))) = p.asIdeal := by
    rw [PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]
  have h2 : PrimeSpectrum.vanishingIdeal
      ((hU.fromSpec : PrimeSpectrum Γ(X, U.1) → X) ⁻¹' closure ({hU.fromSpec p} : Set X)) =
      PrimeSpectrum.vanishingIdeal (closure ({p} : Set (PrimeSpectrum Γ(X, U.1)))) :=
    congrArg PrimeSpectrum.vanishingIdeal hpre
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Closeds.coe_mk]
  exact h2.trans h1

/-- On an integral scheme, the reduced closed subscheme `closure {U.2.fromSpec p}` for a nonzero
prime `p` of `Γ(X, U)` is a proper closed subset of `X`. -/
lemma range_subschemeι_vanishingIdeal_closure_fromSpec_ne_univ {X : Scheme.{u}} [IsIntegral X]
    (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U.1)) (hp : p.asIdeal ≠ ⊥) :
    Set.range (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {U.2.fromSpec p}, isClosed_closure⟩).subschemeι ≠ Set.univ := by
  intro huniv
  have hU : IsAffineOpen U.1 := U.2
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {hU.fromSpec p}, isClosed_closure⟩
  have hcl : closure ({hU.fromSpec p} : Set X) = Set.univ := by
    simpa only [I, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk] using huniv
  have hideal : I.ideal U = p.asIdeal := vanishingIdeal_closure_fromSpec_ideal U p
  have hbot : I.ideal U = ⊥ := by
    have hpre_univ : ((hU.fromSpec : PrimeSpectrum Γ(X, U.1) → X) ⁻¹'
        closure ({hU.fromSpec p} : Set X)) = Set.univ := by
      rw [hcl, Set.preimage_univ]
    have h1 : PrimeSpectrum.vanishingIdeal
        ((hU.fromSpec : PrimeSpectrum Γ(X, U.1) → X) ⁻¹' closure ({hU.fromSpec p} : Set X)) =
        ⊥ :=
      (congrArg PrimeSpectrum.vanishingIdeal hpre_univ).trans
        (PrimeSpectrum.vanishingIdeal_univ.trans (nilradical_eq_zero Γ(X, U.1)))
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Closeds.coe_mk]
    exact h1
  exact hp (hideal.symm.trans hbot)

end LocalVanishing

end

end AlgebraicGeometry.CutkoskyProof
