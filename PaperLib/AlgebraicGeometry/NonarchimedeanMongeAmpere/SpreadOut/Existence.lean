module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SpreadOut.BaseChange
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SpreadOut.Tensor

/-!
# Existence of Noetherian Spread-Out Models over Subrings of `K°`

Proves `exists_noetherian_spreadOut`: every integral, quasi-compact, separated, finite-type scheme
`X` over a nontrivially valued ultrametric field `K` spreads out to an integral, quasi-compact,
separated, finite-type scheme `X₀` over a Noetherian subring `R₀ ⊆ K°` such that `X` is the fiber
product `X₀ ×_{Spec R₀} Spec K°`.

## Main declarations

- `AlgebraicGeometry.exists_noetherian_spreadOut`: spreads out `X / Spec K` to a Noetherian
  model `X₀ ⟶ Spec R₀` with `R₀ ⊆ K°` Noetherian and `X ≅ X₀ ×_{Spec R₀} Spec K°`.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

open SpreadOut

section SpreadingOut

private lemma le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens) :
    V ≤ f ⁻¹ᵁ ⊤ := le_top

/-- **Spreading out theorem**: Every integral, quasi-compact (`CompactSpace`), separated, locally
of finite type scheme `X` over a nontrivially valued ultrametric field `K` spreads out to an
integral, quasi-compact scheme `X₀` with a separated, locally of finite type morphism
`f₀ : X₀ ⟶ Spec (.of R₀)` over a Noetherian subring
`R₀ : Subring (NormedField.valuationSubring K)`, together with `g : X ⟶ X₀` forming a pullback
square `IsPullback g ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) f₀
(Spec.map (CommRingCat.ofHom R₀.subtype))`. -/
theorem exists_noetherian_spreadOut (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] [CompactSpace X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    ∃ (R₀ : Subring (NormedField.valuationSubring K)) (_ : IsNoetherianRing R₀)
      (X₀ : Scheme.{u}) (_ : IsIntegral X₀) (_ : CompactSpace X₀)
      (f₀ : X₀ ⟶ Spec (.of R₀)) (_ : IsSeparated f₀) (_ : LocallyOfFiniteType f₀)
      (g : X ⟶ X₀),
      IsPullback g ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
        f₀ (Spec.map (CommRingCat.ofHom R₀.subtype)) := by
  classical
  -- Step 1: Pseudo-uniformizer `ϖ ∈ K°` with `0 < ‖ϖ‖ < 1` and `IsLocalization.Away ϖ K`.
  obtain ⟨ϖ, hϖ0, hϖ_lt, hlocK⟩ := exists_pseudoUniformizer K
  -- Step 2: Finite affine open cover `U : Fin n → X.Opens` of compact integral `X`.
  have hcov_all : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, (U.1 : Set X) := by
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨ι₀, hι₀⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hcov_all
  -- Drop empty opens if any; every remaining open is nonempty affine, and since `X` is integral
  -- (`Nonempty X`), the filtered finset is nonempty.
  let ι : Finset X.affineOpens := ι₀.filter fun U ↦ (U.1 : Set X).Nonempty
  have hι_cov : ∀ x : X, ∃ U ∈ ι, x ∈ U.1 := by
    intro x
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hι₀ (Set.mem_univ x))
    exact ⟨U, Finset.mem_filter.mpr ⟨hU, ⟨x, hxU⟩⟩, hxU⟩
  have hι_ne : ι.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨U, hU, _⟩ := hι_cov x
    exact ⟨U, hU⟩
  let J : Type u := {U : X.affineOpens // U ∈ ι}
  have hJfin : Finite J := inferInstance
  have hJne : Nonempty J := ⟨⟨hι_ne.choose, hι_ne.choose_spec⟩⟩
  let U : J → X.Opens := fun i ↦ i.1.1
  have hU_aff : ∀ i : J, IsAffineOpen (U i) := fun i ↦ i.1.2
  have hU_ne : ∀ i : J, Nonempty (U i) := fun i ↦
    let ⟨x, hx⟩ := (Finset.mem_filter.mp i.2).2; ⟨⟨x, hx⟩⟩
  have hU_cov : (⨆ i : J, U i) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨V, hV, hxV⟩ := hι_cov x
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  -- Step 3: Embed `K` and every `Γ(X, U i)` into the function field `F := X.functionField`.
  let F : Type u := X.functionField
  let _ : Field F := inferInstance
  let kToF : K →+* F :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
      X.germToFunctionField ⊤).hom
  let _ : Algebra K F := kToF.toAlgebra
  have hU_alg_compat : ∀ (V : X.Opens) [Nonempty V],
      (X.germToFunctionField V).hom.comp
        (((Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ V (le_preimage_top _ _)).hom) = kToF := by
    intro V _
    dsimp only [kToF]
    rw [← CommRingCat.hom_comp, Category.assoc]
    congr 2
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  -- Image subalgebras `A i ⊆ F` and `Aij i j ⊆ F`.
  let A : J → Subalgebra K F := fun i ↦
    have _ : Nonempty (U i) := hU_ne i
    { (X.germToFunctionField (U i)).hom.range with
      algebraMap_mem' := fun c ↦ by
        refine ⟨((Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)) c, ?_⟩
        exact congrFun (congrArg DFunLike.coe (hU_alg_compat (U i))) c }
  let hU_ringEquiv : ∀ i : J, Γ(X, U i) ≃+* A i := fun i ↦
    have _ : Nonempty (U i) := hU_ne i
    RingEquiv.ofBijective
      ((X.germToFunctionField (U i)).hom.rangeRestrict)
      ⟨fun a b h ↦ X.germToFunctionField_injective (U i) (congrArg Subtype.val h),
        fun ⟨y, hy⟩ ↦ by obtain ⟨a, rfl⟩ := hy; exact ⟨a, rfl⟩⟩
  -- Finite type over `K` gives finite generator tuples `s i : Fin (r i) → F` for each `A i`.
  have hA_ft : ∀ i : J, Algebra.FiniteType K (A i) := by
    intro i
    have hft_app : ((X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (X ↘ Spec (.of K)) inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨U i, hU_aff i⟩ (le_preimage_top _ _)
    have hft_K : (((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)).hom).FiniteType :=
      RingHom.FiniteType.comp hft_app
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective)
    have hcomp : (hU_ringEquiv i).toRingHom.comp
        (((Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)).hom) = algebraMap K (A i) := by
      ext c
      exact congrFun (congrArg DFunLike.coe (hU_alg_compat (U i))) c
    rw [← RingHom.finiteType_algebraMap, ← hcomp]
    exact RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ (hU_ringEquiv i).surjective)
      hft_K
  have hgens : ∀ i : J, ∃ (r : ℕ) (s : Fin r → F), A i = Algebra.adjoin K (Set.range s) := by
    intro i
    obtain ⟨S, hS⟩ := (hA_ft i).out
    let e := S.equivFin
    refine ⟨S.card, fun k ↦ ((e.symm k).1 : F), ?_⟩
    apply le_antisymm
    · have hsub : ∀ z : A i, (z : F) ∈ Algebra.adjoin K (Set.range fun k ↦ ((e.symm k).1 : F)) := by
        intro z
        have hz : z ∈ Algebra.adjoin K (S : Set (A i)) := by rw [hS]; trivial
        induction hz using Algebra.adjoin_induction with
        | mem y hy =>
          refine Algebra.subset_adjoin ⟨e ⟨y, hy⟩, ?_⟩
          simp
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add _ _ _ _ ha hb => exact add_mem ha hb
        | mul _ _ _ _ ha hb => exact mul_mem ha hb
      intro x hx
      exact hsub ⟨x, hx⟩
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨k, rfl⟩
      exact (e.symm k).1.2
  choose r s hs_eq using hgens
  -- For each `i`, `ker(MvPolynomial (Fin (r i)) K →ₐ[K] A i)` is finitely generated (Hilbert).
  have hker_fg : ∀ i : J, ∃ Q : Finset (MvPolynomial (Fin (r i)) K),
      Ideal.span (Q : Set (MvPolynomial (Fin (r i)) K)) =
        RingHom.ker (MvPolynomial.aeval (R := K) (s i)).toRingHom := by
    intro i
    have hnoeth : IsNoetherianRing (MvPolynomial (Fin (r i)) K) := inferInstance
    obtain ⟨Q, hQ⟩ := (IsNoetherian.noetherian
      (RingHom.ker (MvPolynomial.aeval (R := K) (s i)).toRingHom))
    exact ⟨Q, hQ⟩
  choose Qker hQker using hker_fg
  -- Step 4: Pairwise intersections `U i ⊓ U j` are nonempty affine and covered by basic opens
  -- `D(f_{ij,α})` in `U i`.
  have _ : IsAffineHom (pullback.diagonal (terminal.from X)) := by
    have _ : IsSeparated (X ↘ Spec (.of K) ≫ terminal.from (Spec (.of K))) := inferInstance
    have hterm : terminal.from X = (X ↘ Spec (.of K)) ≫ terminal.from (Spec (.of K)) :=
      Subsingleton.elim _ _
    have _ : IsSeparated (terminal.from X) := by rw [hterm]; infer_instance
    infer_instance
  have hUij_aff : ∀ i j : J, IsAffineOpen (U i ⊓ U j) := fun i j ↦ (hU_aff i).inf (hU_aff j)
  have hUij_ne : ∀ i j : J, Nonempty (U i ⊓ U j : X.Opens) := fun i j ↦ by
    obtain ⟨x, hx⟩ := hU_ne i
    obtain ⟨y, hy⟩ := hU_ne j
    obtain ⟨z, hz⟩ := PreirreducibleSpace.isPreirreducible_univ (U i) (U j)
      (U i).isOpen (U j).isOpen ⟨x, trivial, hx⟩ ⟨y, trivial, hy⟩
    exact ⟨⟨z, hz.2.1, hz.2.2⟩⟩
  -- For each `(i, j)`, cover `U i ⊓ U j` by finitely many basic opens `X.basicOpen f`.
  have hbasic_cov : ∀ i j : J,
      ∃ (T : Finset (A i)),
        (∀ f ∈ T, ∀ k : Fin (r j), ∃ n : ℕ, (f : F) ^ n * (s j k) ∈ A i) ∧
        (1 : F) ∈ Ideal.span (Set.image (fun f : A i ↦ (f : F)) (T : Set (A i))) ∧
        (∃ c : A i → F, (∀ f ∈ T, c f ∈ (A i ⊔ A j : Subalgebra K F)) ∧
          ∑ f ∈ T, c f * (f : F) = 1) ∧
        (U i ⊓ U j = ⨆ f ∈ T, X.basicOpen ((hU_ringEquiv i).symm f)) := by
    intro i j
    have _ : Nonempty (U i) := hU_ne i
    have _ : Nonempty (U j) := hU_ne j
    have _ : Nonempty (U i ⊓ U j : X.Opens) := hUij_ne i j
    -- Every `x ∈ U i ⊓ U j` lies in some basic open `X.basicOpen g ⊆ U i ⊓ U j`.
    have hpt : ∀ x : (U i ⊓ U j : X.Opens), ∃ g : Γ(X, U i),
        x.1 ∈ X.basicOpen g ∧ X.basicOpen g ≤ U i ⊓ U j := by
      intro x
      obtain ⟨g, hg_le, hgx⟩ := (hU_aff i).exists_basicOpen_le (V := U i ⊓ U j) x x.2.1
      exact ⟨g, hgx, hg_le⟩
    choose g_pt hg_mem hg_le using hpt
    have hcomp : IsCompact ((U i ⊓ U j : X.Opens) : Set X) := (hUij_aff i j).isCompact
    obtain ⟨pts, hpts⟩ := hcomp.elim_finite_subcover
      (fun x : (U i ⊓ U j : X.Opens) ↦ (X.basicOpen (g_pt x) : Set X))
      (fun x ↦ (X.basicOpen (g_pt x)).isOpen)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hg_mem ⟨x, hx⟩⟩)
    let T : Finset (A i) := pts.image fun x ↦ hU_ringEquiv i (g_pt x)
    have hcov_eq : U i ⊓ U j = ⨆ f ∈ T, X.basicOpen ((hU_ringEquiv i).symm f) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hpts hx)
        refine Opens.mem_iSup.mpr ⟨hU_ringEquiv i (g_pt y), Opens.mem_iSup.mpr
          ⟨Finset.mem_image_of_mem _ hy, ?_⟩⟩
        simpa using hxy
      · refine iSup₂_le fun f hf ↦ ?_
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hf
        simpa using hg_le y
    -- Clearing denominators: on `X.basicOpen g ≤ U i ⊓ U j`, every `s j k ∈ Γ(X, U j)` restricts to
    -- `Γ(X, X.basicOpen g) = Localization.Away g`, so `g^n * s j k ∈ Γ(X, U i)`.
    have hclear_T : ∀ f ∈ T, ∀ k : Fin (r j), ∃ n : ℕ, (f : F) ^ n * s j k ∈ A i := by
      intro f hf k
      let g : Γ(X, U i) := (hU_ringEquiv i).symm f
      have hg_le' : X.basicOpen g ≤ U i ⊓ U j := by
        rw [hcov_eq]; exact le_iSup₂ (f := fun f' _ ↦ X.basicOpen ((hU_ringEquiv i).symm f')) f hf
      have hloc := (hU_aff i).isLocalization_basicOpen g
      -- Restrict `s j k` from `U j` to `X.basicOpen g`.
      let sj_sec : Γ(X, U j) :=
        (hU_ringEquiv j).symm ⟨s j k, hs_eq j ▸ Algebra.subset_adjoin ⟨k, rfl⟩⟩
      let res_sec : Γ(X, X.basicOpen g) :=
        X.presheaf.map (homOfLE (hg_le'.trans inf_le_right)).op sj_sec
      -- Map into `F` via `germToFunctionField` (if `X.basicOpen g` is empty then `g = 0`).
      by_cases hne : (X.basicOpen g : Set X).Nonempty
      · obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers g) res_sec
        refine ⟨n, ?_⟩
        have _ : Nonempty (X.basicOpen g) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
        have hgerm_eq := congrArg (X.germToFunctionField (X.basicOpen g)) ha
        have hg_val : X.germToFunctionField (U i) g = (f : F) := by
          have h := (hU_ringEquiv i).apply_symm_apply f
          exact congrArg Subtype.val h
        have hsj_val : X.germToFunctionField (U j) sj_sec = s j k := by
          have h := (hU_ringEquiv j).apply_symm_apply
            ⟨s j k, hs_eq j ▸ Algebra.subset_adjoin ⟨k, rfl⟩⟩
          exact congrArg Subtype.val h
        have hres_germ : X.germToFunctionField (X.basicOpen g) res_sec = s j k := by
          rw [← hsj_val]
          exact X.presheaf.germ_res_apply (homOfLE (hg_le'.trans inf_le_right))
            (genericPoint X) _ sj_sec
        have ha_germ : X.germToFunctionField (X.basicOpen g)
            (X.presheaf.map (homOfLE (X.basicOpen_le g)).op a) =
            X.germToFunctionField (U i) a :=
          X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le g)) (genericPoint X) _ a
        have hgn_germ : X.germToFunctionField (X.basicOpen g)
            (X.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ n)) = (f : F) ^ n := by
          rw [X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le g)) (genericPoint X) _ (g ^ n),
            map_pow, hg_val]
        have hmul_eq : s j k * (f : F) ^ n = X.germToFunctionField (U i) a := by
          have h1 : X.germToFunctionField (X.basicOpen g)
              (res_sec * X.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ n)) =
              X.germToFunctionField (X.basicOpen g)
                (X.presheaf.map (homOfLE (X.basicOpen_le g)).op a) := hgerm_eq
          rw [map_mul, hres_germ, hgn_germ, ha_germ] at h1
          exact h1
        rw [mul_comm, hmul_eq]
        exact ⟨a, rfl⟩
      · -- `X.basicOpen g = ∅`, so `g = 0` on integral `U i`, hence `f = 0`.
        have hg0 : g = 0 := by
          by_contra hne0
          have hgen := genericPoint_spec X
          have hmem : genericPoint X ∈ U i :=
            (hgen.mem_open_set_iff (U i).isOpen).mpr ⟨(hU_ne i).some.1, trivial, (hU_ne i).some.2⟩
          have hgb : genericPoint X ∈ X.basicOpen g := by
            rw [Scheme.mem_basicOpen X g (genericPoint X) hmem, isUnit_iff_ne_zero]
            intro hzero
            have h0 : X.germToFunctionField (U i) g = 0 := hzero
            exact hne0 (X.germToFunctionField_injective (U i) (h0.trans (map_zero _).symm))
          exact hne ⟨genericPoint X, hgb⟩
        have hf0 : (f : F) = 0 := by
          have h := (hU_ringEquiv i).apply_symm_apply f
          rw [show (hU_ringEquiv i).symm f = 0 from hg0, map_zero] at h
          exact (congrArg Subtype.val h).symm
        exact ⟨1, by rw [hf0, pow_one, zero_mul]; exact zero_mem _⟩
    -- Partition of unity `∑ c f * f = 1` in `A i ⊔ A j` (since `Γ(X, U i ⊓ U j) ≅ A i ⊔ A j`).
    have hAij_eq : (X.germToFunctionField (U i ⊓ U j : X.Opens)).hom.range =
        (A i ⊔ A j : Subalgebra K F).toSubring := by
      rw [affine_inter_germ_range_eq_sup (K := K) X (U i) (U j) (hU_aff i) (hU_aff j)]
      apply le_antisymm
      · exact sup_le (fun x hx ↦ (le_sup_left : A i ≤ A i ⊔ A j) hx)
          (fun x hx ↦ (le_sup_right : A j ≤ A i ⊔ A j) hx)
      · change (A i ⊔ A j : Subalgebra K F).toSubring ≤ (A i).toSubring ⊔ (A j).toSubring
        have hsub : A i ⊔ A j ≤
            { (A i).toSubring ⊔ (A j).toSubring with
              algebraMap_mem' := fun c ↦ (le_sup_left : (A i).toSubring ≤ _)
                (Subalgebra.algebraMap_mem (A i) c) } :=
          sup_le (fun x hx ↦ (le_sup_left : (A i).toSubring ≤ _) hx)
            (fun x hx ↦ (le_sup_right : (A j).toSubring ≤ _) hx)
        exact fun x hx ↦ hsub hx
    -- Now since `U i ⊓ U j = ⨆ f ∈ T, X.basicOpen ((hU_ringEquiv i).symm f)`, the restrictions of
    -- `T` generate the unit ideal of `Γ(X, U i ⊓ U j)`.
    let fRes : A i → Γ(X, U i ⊓ U j) := fun f ↦
      X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op ((hU_ringEquiv i).symm f)
    have hspan_top : Ideal.span (fRes '' (T : Set (A i))) = ⊤ := by
      rw [← (hUij_aff i j).iSup_basicOpen_eq_self_iff]
      apply le_antisymm
      · exact iSup_le fun f ↦ X.basicOpen_le f.1
      · refine hcov_eq.le.trans (iSup₂_le fun f hf ↦ ?_)
        have hle_b : X.basicOpen ((hU_ringEquiv i).symm f) ≤ X.basicOpen (fRes f) := by
          intro x hx
          have hxij : x ∈ U i ⊓ U j := by
            rw [hcov_eq]
            exact Opens.mem_iSup.mpr ⟨f, Opens.mem_iSup.mpr ⟨hf, hx⟩⟩
          rw [Scheme.basicOpen_res]
          exact ⟨hxij, hx⟩
        exact hle_b.trans (le_iSup (fun g : fRes '' (T : Set (A i)) ↦ X.basicOpen g.1)
          ⟨fRes f, ⟨f, hf, rfl⟩⟩)
    have h1_mem : (1 : Γ(X, U i ⊓ U j)) ∈ Ideal.span (fRes '' (T : Set (A i))) := by
      rw [hspan_top]; trivial
    rw [Finsupp.mem_span_image_iff_linearCombination] at h1_mem
    obtain ⟨l, hl_supp, hl_eq⟩ := h1_mem
    let cFun : A i → F := fun f ↦ X.germToFunctionField (U i ⊓ U j : X.Opens) (l f)
    have hc_mem : ∀ f ∈ T, cFun f ∈ (A i ⊔ A j : Subalgebra K F) := by
      intro f _
      have h : cFun f ∈ (X.germToFunctionField (U i ⊓ U j : X.Opens)).hom.range := ⟨l f, rfl⟩
      rw [hAij_eq] at h
      exact h
    have hc_sum : ∑ f ∈ T, cFun f * (f : F) = 1 := by
      have h1 := congrArg (X.germToFunctionField (U i ⊓ U j : X.Opens)) hl_eq
      rw [map_one] at h1
      have h2 : X.germToFunctionField (U i ⊓ U j : X.Opens)
          (Finsupp.linearCombination Γ(X, U i ⊓ U j) fRes l) =
          ∑ f ∈ l.support, cFun f * (f : F) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [smul_eq_mul, map_mul]
        congr 1
        have hgerm : X.germToFunctionField (U i ⊓ U j : X.Opens) (fRes f) =
            X.germToFunctionField (U i) ((hU_ringEquiv i).symm f) :=
          X.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint X) _ _
        rw [hgerm]
        exact congrArg Subtype.val ((hU_ringEquiv i).apply_symm_apply f)
      rw [h2] at h1
      rw [← h1]
      refine (Finset.sum_subset (fun f hf ↦ hl_supp hf) fun f _ hnot ↦ ?_).symm
      have hl0 : l f = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [cFun, hl0]
    refine ⟨T, hclear_T, ?_, ⟨cFun, hc_mem, hc_sum⟩, hcov_eq⟩
    rw [← hc_sum]
    exact Ideal.sum_mem _ fun f hf ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, rfl⟩)
  choose T_cov hT_clear _ hT_part hT_eq using hbasic_cov
  -- Step 5: Pick polynomials over `K` witnessing `T_cov`, `hT_clear`, `hT_part`, collect ALL
  -- finitely many `K`-coefficients into a single `Finset K`, and build Noetherian `R₀ ⊆ K°`.
  have hpoly_A : ∀ (i : J) (x : F), x ∈ A i →
      ∃ P : MvPolynomial (Fin (r i)) K, MvPolynomial.aeval (R := K) (s i) P = x := by
    intro i x hx
    rw [hs_eq i] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨MvPolynomial.X k, by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C c, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨P, rfl⟩ := ha; obtain ⟨Q, rfl⟩ := hb; exact ⟨P + Q, map_add _ _ _⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨P, rfl⟩ := ha; obtain ⟨Q, rfl⟩ := hb; exact ⟨P * Q, map_mul _ _ _⟩
  have hpoly_sup : ∀ (i j : J) (x : F), x ∈ (A i ⊔ A j : Subalgebra K F) →
      ∃ P : MvPolynomial (Fin (r i) ⊕ Fin (r j)) K,
        MvPolynomial.aeval (R := K) (Sum.elim (s i) (s j)) P = x := by
    intro i j x hx
    have hrange : Set.range (Sum.elim (s i) (s j)) = Set.range (s i) ∪ Set.range (s j) := by
      ext y; simp
    have hsup : (A i ⊔ A j : Subalgebra K F) =
        Algebra.adjoin K (Set.range (Sum.elim (s i) (s j))) := by
      rw [hs_eq i, hs_eq j, ← Algebra.adjoin_union, hrange]
    rw [hsup] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨MvPolynomial.X k, by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C c, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨P, rfl⟩ := ha; obtain ⟨Q, rfl⟩ := hb; exact ⟨P + Q, map_add _ _ _⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨P, rfl⟩ := ha; obtain ⟨Q, rfl⟩ := hb; exact ⟨P * Q, map_mul _ _ _⟩
  -- Choose witness polynomials and exponents.
  choose P_T hP_T using fun (i j : J) (f : T_cov i j) ↦ hpoly_A i f.1.1 f.1.2
  choose n_clr hn_clr using fun (i j : J) (f : T_cov i j) (k : Fin (r j)) ↦
    hT_clear i j f.1 f.2 k
  choose P_clr hP_clr using fun (i j : J) (f : T_cov i j) (k : Fin (r j)) ↦
    hpoly_A i ((f.1 : F) ^ n_clr i j f k * s j k) (hn_clr i j f k)
  choose c_part hc_part_mem hc_part_sum using hT_part
  choose P_part hP_part using fun (i j : J) (f : T_cov i j) ↦
    hpoly_sup i j (c_part i j f.1) (hc_part_mem i j f.1 f.2)
  -- Helper: finite set of coefficients of a multivariate polynomial.
  let coeffsOf {σ : Type} (P : MvPolynomial σ K) : Finset K := P.support.image P.coeff
  -- Collect all finitely many `K`-coefficients using `[Fintype J]`.
  let _ : Fintype J := Fintype.ofFinite J
  let C1 : Finset K := Finset.univ.biUnion fun i : J ↦
    (Qker i).biUnion fun q ↦ coeffsOf q
  let C2 : Finset K := Finset.univ.biUnion fun i : J ↦ Finset.univ.biUnion fun j : J ↦
    (T_cov i j).attach.biUnion fun f ↦ coeffsOf (P_T i j f)
  let C3 : Finset K := Finset.univ.biUnion fun i : J ↦ Finset.univ.biUnion fun j : J ↦
    (T_cov i j).attach.biUnion fun f ↦ Finset.univ.biUnion fun k : Fin (r j) ↦
      coeffsOf (P_clr i j f k)
  let C4 : Finset K := Finset.univ.biUnion fun i : J ↦ Finset.univ.biUnion fun j : J ↦
    (T_cov i j).attach.biUnion fun f ↦ coeffsOf (P_part i j f)
  let C : Finset K := C1 ∪ C2 ∪ C3 ∪ C4
  -- Clear denominators of `C` into `K°` using `IsLocalization.Away ϖ K`.
  have hC_clear : ∀ x : K, ∃ (m : ℕ) (a : NormedField.valuationSubring K),
      (ϖ : K) ^ m * x = (a : K) := by
    intro x
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers ϖ) x
    exact ⟨m, a, by simpa [mul_comm] using ha⟩
  choose mC aC haC using hC_clear
  let S₀ : Finset (NormedField.valuationSubring K) := insert ϖ (C.image aC)
  let R₀ : Subring (NormedField.valuationSubring K) := Subring.closure (S₀ : Set _)
  have hR₀_ft : Algebra.FiniteType ℤ R₀ := by
    refine ⟨⟨S₀.attach.image fun x ↦ ⟨x.1, Subring.subset_closure x.2⟩, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Subring.closure_induction with
    | mem y hy =>
      exact Algebra.subset_adjoin (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
    | zero => exact zero_mem _
    | one => exact one_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | neg _ _ ha => exact neg_mem ha
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  have hR₀_noeth : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing ℤ R₀
  have hϖ_R₀ : ϖ ∈ R₀ := Subring.subset_closure (Finset.mem_insert_self ϖ _)
  -- Obtain `R = R₀[1/ϖ] ⊆ K` and the pullback square `Spec K ≅ Spec R ×_{Spec R₀} Spec K°`.
  obtain ⟨iR₀R, hiR₀R_coe, hlocR, hopenR, hlftR, hpb_base⟩ :=
    isPullback_specLocalizationAway ϖ hϖ0 hlocK R₀ hϖ_R₀
  let R : Subring K :=
    Subring.closure (Set.range ((NormedField.valuationSubring K).subtype.comp R₀.subtype) ∪
      {(ϖ : K)⁻¹})
  have hC_sub_R : ∀ x ∈ C, x ∈ R := by
    intro x hx
    have ha_R₀ : aC x ∈ R₀ := Subring.subset_closure (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem aC hx))
    have ha_R : (aC x : K) ∈ R := Subring.subset_closure (Or.inl ⟨⟨aC x, ha_R₀⟩, rfl⟩)
    have hinv_R : (ϖ : K)⁻¹ ∈ R := Subring.subset_closure (Or.inr rfl)
    have hx_eq : x = ((ϖ : K)⁻¹) ^ mC x * (aC x : K) := by
      rw [← haC x, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hϖ0, one_pow, one_mul]
    rw [hx_eq]
    exact mul_mem (pow_mem hinv_R _) ha_R
  -- Any polynomial with coefficients in `C` evaluates into the `R`-subring generated by `s`.
  let RF : Subring F := R.map (algebraMap K F)
  let A₀ : J → Subring F := fun i ↦
    Subring.closure (Set.range ((algebraMap K F).comp R.subtype) ∪ Set.range (s i))
  have hpoly_mem_A₀ : ∀ (i : J) (P : MvPolynomial (Fin (r i)) K),
      (∀ m : Fin (r i) →₀ ℕ, P.coeff m ∈ R) →
      MvPolynomial.aeval (R := K) (s i) P ∈ A₀ i := by
    intro i P hPR
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine sum_mem fun m _ ↦ mul_mem ?_ ?_
    · exact Subring.subset_closure (Or.inl ⟨⟨P.coeff m, hPR m⟩, rfl⟩)
    · exact prod_mem fun k _ ↦ pow_mem (Subring.subset_closure (Or.inr ⟨k, rfl⟩)) _
  have hpoly_mem_sup : ∀ (i j : J) (P : MvPolynomial (Fin (r i) ⊕ Fin (r j)) K),
      (∀ m, P.coeff m ∈ R) →
      MvPolynomial.aeval (R := K) (Sum.elim (s i) (s j)) P ∈ (A₀ i ⊔ A₀ j : Subring F) := by
    intro i j P hPR
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine sum_mem fun m _ ↦ mul_mem ?_ ?_
    · exact (le_sup_left : A₀ i ≤ A₀ i ⊔ A₀ j)
        (Subring.subset_closure (Or.inl ⟨⟨P.coeff m, hPR m⟩, rfl⟩))
    · refine prod_mem fun k _ ↦ pow_mem ?_ _
      cases k with
      | inl k₁ =>
        exact (le_sup_left : A₀ i ≤ A₀ i ⊔ A₀ j)
          (Subring.subset_closure (Or.inr ⟨k₁, rfl⟩))
      | inr k₂ =>
        exact (le_sup_right : A₀ j ≤ A₀ i ⊔ A₀ j)
          (Subring.subset_closure (Or.inr ⟨k₂, rfl⟩))
  have hcoeff_mem_R : ∀ {σ : Type} {P : MvPolynomial σ K},
      (coeffsOf P ⊆ C) → ∀ m : σ →₀ ℕ, P.coeff m ∈ R := by
    intro σ P hsub m
    by_cases hm : m ∈ P.support
    · exact hC_sub_R _ (hsub (Finset.mem_image_of_mem P.coeff hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact zero_mem R
  -- Step 6: Build `G : SubringGlueInput F` and assemble `X₀ := G.glued`.
  have hT_mem_A₀ : ∀ (i j : J) (f : T_cov i j), (f.1 : F) ∈ A₀ i := by
    intro i j f
    rw [← hP_T i j f]
    refine hpoly_mem_A₀ i (P_T i j f) (hcoeff_mem_R fun x hx ↦ ?_)
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨f, Finset.mem_attach _ _, hx⟩⟩⟩
  let T₀ : ∀ i j : J, Finset (A₀ i) := fun i j ↦
    (T_cov i j).attach.image fun f ↦ ⟨f.1.1, hT_mem_A₀ i j f⟩
  have hRF_le : ∀ i : J, RF ≤ A₀ i := by
    intro i x hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact Subring.subset_closure (Or.inl ⟨⟨c, hc⟩, rfl⟩)
  have hA₀_ft : ∀ i : J,
      @Algebra.FiniteType RF (A₀ i) _ _ (Subring.inclusion (hRF_le i)).toAlgebra := by
    intro i
    let _ : Algebra RF (A₀ i) := (Subring.inclusion (hRF_le i)).toAlgebra
    refine ⟨⟨Finset.univ.image fun k : Fin (r i) ↦
      ⟨s i k, Subring.subset_closure (Or.inr ⟨k, rfl⟩)⟩, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hmem : ∀ y (hy : y ∈ Subring.closure
        (Set.range ((algebraMap K F).comp R.subtype) ∪ Set.range (s i))),
        (⟨y, hy⟩ : A₀ i) ∈ Algebra.adjoin RF
          ((Finset.univ.image fun k : Fin (r i) ↦
            (⟨s i k, Subring.subset_closure (Or.inr ⟨k, rfl⟩)⟩ : A₀ i)) : Set (A₀ i)) := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem z hz =>
        rcases hz with ⟨c, rfl⟩ | ⟨k, rfl⟩
        · exact Subalgebra.algebraMap_mem _ (⟨algebraMap K F c.1, ⟨c.1, c.2, rfl⟩⟩ : RF)
        · exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      | zero => exact zero_mem _
      | one => exact one_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | neg _ _ ha => exact neg_mem ha
      | mul _ _ _ _ ha hb => exact mul_mem ha hb
    exact hmem x hx
  have hG_clear : ∀ (i j : J), ∀ f ∈ T₀ i j, ∀ b : (A₀ i ⊔ A₀ j : Subring F),
      ∃ n : ℕ, (f : F) ^ n * (b : F) ∈ A₀ i := by
    intro i j f hf ⟨b, hb⟩
    obtain ⟨f', _, rfl⟩ := Finset.mem_image.mp hf
    let S_clr : Subring F :=
      { carrier := {x : F | ∃ n : ℕ, (f'.1 : F) ^ n * x ∈ A₀ i}
        zero_mem' := ⟨0, by simp⟩
        one_mem' := ⟨0, by simp⟩
        add_mem' := fun {a₁ a₂} ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ ↦ by
          refine ⟨n₁ + n₂, ?_⟩
          have h1 : (f'.1 : F) ^ (n₁ + n₂) * (a₁ + a₂) =
              (f'.1 : F) ^ n₂ * ((f'.1 : F) ^ n₁ * a₁) +
              (f'.1 : F) ^ n₁ * ((f'.1 : F) ^ n₂ * a₂) := by rw [pow_add]; ring
          rw [h1]
          exact add_mem (mul_mem (pow_mem (hT_mem_A₀ i j f') _) hn₁)
            (mul_mem (pow_mem (hT_mem_A₀ i j f') _) hn₂)
        neg_mem' := fun {a₁} ⟨n₁, hn₁⟩ ↦ ⟨n₁, by rw [mul_neg]; exact neg_mem hn₁⟩
        mul_mem' := fun {a₁ a₂} ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ ↦ by
          refine ⟨n₁ + n₂, ?_⟩
          have h1 : (f'.1 : F) ^ (n₁ + n₂) * (a₁ * a₂) =
              ((f'.1 : F) ^ n₁ * a₁) * ((f'.1 : F) ^ n₂ * a₂) := by rw [pow_add]; ring
          rw [h1]
          exact mul_mem hn₁ hn₂ }
    have hle_clr : A₀ i ⊔ A₀ j ≤ S_clr := by
      refine sup_le (fun x hx ↦ ⟨0, by simpa using hx⟩) (Subring.closure_le.mpr ?_)
      rintro w (⟨c, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨0, by simpa using Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩
      · refine ⟨n_clr i j f' k, ?_⟩
        rw [← hP_clr i j f' k]
        refine hpoly_mem_A₀ i (P_clr i j f' k) (hcoeff_mem_R fun x hx ↦ ?_)
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
            ⟨f', Finset.mem_attach _ _, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩⟩⟩⟩
    exact hle_clr hb
  have hG_span : ∀ i j : J, (1 : (A₀ i ⊔ A₀ j : Subring F)) ∈
      Ideal.span ((fun f : A₀ i ↦
          (⟨f.1, (le_sup_left : A₀ i ≤ A₀ i ⊔ A₀ j) f.2⟩ : (A₀ i ⊔ A₀ j : Subring F))) ''
        (T₀ i j : Set (A₀ i))) := by
    intro i j
    have hc_mem_sup : ∀ f : T_cov i j, c_part i j f.1 ∈ (A₀ i ⊔ A₀ j : Subring F) := by
      intro f
      rw [← hP_part i j f]
      refine hpoly_mem_sup i j (P_part i j f) (hcoeff_mem_R fun x hx ↦ ?_)
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨f, Finset.mem_attach _ _, hx⟩⟩⟩
    have h1_eq : (1 : (A₀ i ⊔ A₀ j : Subring F)) =
        ∑ f ∈ (T_cov i j).attach,
          (⟨c_part i j f.1, hc_mem_sup f⟩ : (A₀ i ⊔ A₀ j : Subring F)) *
            ⟨f.1.1, (le_sup_left : A₀ i ≤ A₀ i ⊔ A₀ j) (hT_mem_A₀ i j f)⟩ := by
      apply Subtype.ext
      push_cast
      rw [Finset.sum_attach (T_cov i j) (fun f ↦ c_part i j f * (f : F))]
      exact (hc_part_sum i j).symm
    rw [h1_eq]
    refine Ideal.sum_mem _ fun f _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    exact ⟨⟨f.1.1, hT_mem_A₀ i j f⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ f), rfl⟩
  let G : SubringGlueInput F :=
    { R := RF
      J := J
      hJfin := hJfin
      hJne := hJne
      A := A₀
      hRA := hRF_le
      hft := hA₀_ft
      T := T₀
      hclear := hG_clear
      hspan := hG_span }
  let X₀ : Scheme.{u} := G.glued
  have _ : ∀ i : J, IsOpenImmersion (G.glueData.ι i) := fun i ↦ G.glueData.ι_isOpenImmersion i
  have hX₀_int : IsIntegral X₀ := G.isIntegral_glued
  have hX₀_comp : CompactSpace X₀ := G.compactSpace_glued
  -- Identify `RF ≃+* R` (since `algebraMap K F` is injective on the field `K`).
  let eRF : R ≃+* RF :=
    RingEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨algebraMap K F x.1, ⟨x.1, x.2, rfl⟩⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
         map_zero' := Subtype.ext (map_zero _)
         map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) } : R →+* RF)
      ⟨fun a b h ↦ Subtype.ext ((algebraMap K F).injective (congrArg Subtype.val h)),
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  let fR : X₀ ⟶ Spec (.of R) := G.toSpecR ≫ Spec.map eRF.toCommRingCatIso.hom
  let f₀ : X₀ ⟶ Spec (.of R₀) := fR ≫ Spec.map (CommRingCat.ofHom iR₀R)
  have hfR_sep : IsSeparated fR := by
    have _ : IsSeparated G.toSpecR := G.isSeparated_toSpecR
    infer_instance
  have hfR_lft : LocallyOfFiniteType fR := by
    have _ : LocallyOfFiniteType G.toSpecR := G.locallyOfFiniteType_toSpecR
    infer_instance
  have hf₀_sep : IsSeparated f₀ := inferInstance
  have hf₀_lft : LocallyOfFiniteType f₀ := inferInstance
  -- Step 7: Construct `g : X ⟶ X₀` and prove `IsPullback g (X ↘ Spec K) fR (Spec K → Spec R)`.
  have hA₀_le_A : ∀ i : J, A₀ i ≤ (A i).toSubring := by
    intro i x hx
    induction hx using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨c, rfl⟩ | ⟨k, rfl⟩
      · exact Subalgebra.algebraMap_mem (A i) c.1
      · rw [hs_eq i]; exact Algebra.subset_adjoin ⟨k, rfl⟩
    | zero => exact zero_mem _
    | one => exact one_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | neg _ _ ha => exact neg_mem ha
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  have hT_cov_eq : ∀ i j : G.J, U i ⊓ U j =
      ⨆ f ∈ G.T i j, X.basicOpen ((hU_ringEquiv i).symm ⟨f.1, hA₀_le_A i f.2⟩) := by
    intro i j
    rw [hT_eq i j]
    apply le_antisymm
    · refine iSup₂_le fun f hf ↦ ?_
      exact le_iSup₂_of_le ⟨f.1, hT_mem_A₀ i j ⟨f, hf⟩⟩
        (Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩) le_rfl
    · refine iSup₂_le fun f hf ↦ ?_
      obtain ⟨f', _, rfl⟩ := Finset.mem_image.mp hf
      exact le_iSup₂_of_le f'.1 f'.2 le_rfl
  obtain ⟨g, hpb_top⟩ := spreadOut_baseChange_isPullback (K := K) X hU_alg_compat R G eRF
    (fun _ ↦ rfl) U hU_aff hU_ne hUij_aff hUij_ne hU_cov A hU_ringEquiv
    (fun i a ↦ rfl) hA₀_le_A hT_cov_eq (fun i ↦ by
      exact algEquivTensorOfKerGen R (r i) (s i) (A i) (hs_eq i) (A₀ i) rfl
        (fun P hP ↦ by
          refine ⟨Qker i, fun q hq ↦ ⟨?_, hcoeff_mem_R fun x hx ↦ ?_⟩, ?_⟩
          · rw [← hQker i]; exact Ideal.subset_span hq
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨q, hq, hx⟩⟩
          · rw [hQker i]; exact hP))
  -- Paste the top pullback square with `hpb_base` (`Spec K ≅ Spec R ×_{Spec R₀} Spec K°`)!
  have hpb_full : IsPullback g ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)
      f₀ (Spec.map (CommRingCat.ofHom R₀.subtype)) :=
    hpb_top.paste_vert hpb_base
  exact ⟨R₀, hR₀_noeth, X₀, hX₀_int, hX₀_comp, f₀, hf₀_sep, hf₀_lft, g, hpb_full⟩

end SpreadingOut

end AlgebraicGeometry
