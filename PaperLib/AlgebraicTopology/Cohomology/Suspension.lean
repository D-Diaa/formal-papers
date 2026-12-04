module

public import PaperLib.AlgebraicTopology.Cohomology.Nilpotency
public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import PaperLib.AlgebraicTopology.SingularHomology.Suspension

/-!
# Cohomological Suspension Isomorphisms, Cup-Product Vanishing, and Suspension Cup Length

For an open cover `U ∪ V = Set.univ` of a space `X : TopCat.{w}` and any pair of objects `R, M` in a
`k`-linear abelian category `C` with coproducts in universe `w`, the Mayer–Vietoris connecting
morphism `TopCat.singularCohomologyMayerVietorisδ` in degree `0` annihilates the coaugmentation
`TopCat.singularCohomology₀η` of `U ∩ V`. Passing to the quotient in degree `0` yields the reduced
Mayer–Vietoris connecting morphism `TopCat.reducedSingularCohomologyMayerVietorisδ` from
`H̃ⁿ(U ∩ V; R, M)` to `H̃ᵐ(X; R, M)` (`n + 1 = m`), which is natural in covered maps and is
an isomorphism whenever `U` and `V` have vanishing reduced singular cohomology in degrees `n` and
`m` (in particular whenever `U` and `V` are contractible, unconditionally including `U ∩ V = ∅`).

Applying this reduced Mayer–Vietoris isomorphism to the contractible pole complements
`TauCeti.TopologicalSuspension.upperCap` (`ΣX \ {S}`) and `TauCeti.TopologicalSuspension.lowerCap`
(`ΣX \ {N}`) of the unreduced topological suspension `TauCeti.TopologicalSuspension X`, together
with the open-cover cup-product vanishing theorem from
`PaperLib.AlgebraicTopology.Cohomology.Nilpotency`, establishes:

1. **Cohomological suspension and iterated suspension isomorphisms**:
   Whenever `X` is nonempty, `ΣX` is path-connected and `H̃⁰(ΣX; R, M) = 0`
   (`TauCeti.isZero_reducedSingularCohomology_zero_topologicalSuspension`), contrasted with
   `X = ∅` where `Σ∅` consists of two discrete poles and `H̃⁰(Σ∅; R, M) ≃ₗ[k] (R ⟶ M)`
   (`TauCeti.topologicalSuspensionReducedCohomologyZeroEmptyEquiv`). Unconditionally for every
   topological space `X` (including `X = ∅`) and all degrees `n, m : ℕ`, there are natural
   `k`-linear suspension and iterated suspension isomorphisms
   `TauCeti.topologicalSuspensionReducedCohomologyIso : H̃ⁿ(X; R, M) ≅ H̃ⁿ⁺¹(ΣX; R, M)` and
   `TauCeti.iteratedTopologicalSuspensionReducedCohomologyIso : H̃ⁿ(X; R, M) ≅ H̃ⁿ⁺ᵐ(ΣᵐX; R, M)`.
2. **Identical vanishing of positive-degree cup products on suspensions**:
   In any `k`-linear abelian monoidal category `C` with coproducts, for every space `X`, all
   positive degrees `p ≠ 0`, `q ≠ 0` (`p + q = n`), and all classes `α ∈ Hᵖ(ΣX; R, M)` and
   `β ∈ H^q(ΣX; S, N)`, `TopCat.singularCup_topologicalSuspension_eq_zero` proves `α ⌣ β = 0`
   (together with `TopCat.singularCupPow_two_topologicalSuspension_eq_zero`).
3. **Exact characterization of Lusternik–Schnirelmann cup length on suspensions**:
   Over any commutative ring `k`, `TauCeti.lsCupLength (TopologicalSuspension X) k ≤ 1`
   (`TauCeti.lsCupLength_topologicalSuspension_le_one`), with `= 0` if and only if
   `∀ n, IsZero (H̃ⁿ(X; k))` (`TauCeti.lsCupLength_topologicalSuspension_eq_zero_iff`) and `= 1`
   if and only if `∃ n, ¬ IsZero (H̃ⁿ(X; k))`
   (`TauCeti.lsCupLength_topologicalSuspension_eq_one_iff`), witnessed over `ℤ` by
   `lsCupLength (ΣS⁰) ℤ = 1` versus `lsCupLength (ΣPUnit) ℤ = 0`.

## Main declarations

- `TopCat.singularCohomology₀η_comp_singularCohomologyMayerVietorisδ`,
  `TopCat.reducedSingularCohomologyMayerVietorisδ`,
  `TopCat.reducedSingularCohomologyπ_comp_reducedSingularCohomologyMayerVietorisδ`,
  `TopCat.reducedSingularCohomologyMayerVietorisδ_naturality`,
  `TopCat.epi_reducedSingularCohomologyMayerVietorisδ`,
  `TopCat.mono_reducedSingularCohomologyMayerVietorisδ`,
  `TopCat.isIso_reducedSingularCohomologyMayerVietorisδ`,
  `TopCat.isIso_reducedSingularCohomologyMayerVietorisδ_of_contractible`: reduced Mayer–Vietoris
  connecting morphism in singular cohomology, naturality, and acyclicity/contractibility
  isomorphism criteria.
- `TauCeti.isZero_reducedSingularCohomology_zero_topologicalSuspension`,
  `TauCeti.topologicalSuspensionReducedCohomologyZeroEmptyEquiv`: degree-zero reduced cohomology of
  `ΣX` in the nonempty and empty regimes.
- `TauCeti.topologicalSuspensionReducedCohomologyIso`,
  `TauCeti.topologicalSuspensionReducedCohomologyIso_hom`,
  `TauCeti.topologicalSuspensionReducedCohomologyIso_hom_naturality`,
  `TauCeti.iteratedTopologicalSuspensionReducedCohomologyIso`,
  `TauCeti.iteratedTopologicalSuspensionReducedCohomologyIso_hom_naturality`: unconditional
  cohomological suspension and iterated suspension isomorphisms and their naturality.
- `TopCat.singularCup_topologicalSuspension_eq_zero`,
  `TopCat.singularCupPow_two_topologicalSuspension_eq_zero`: vanishing of all positive-degree cup
  products and cup squares on `TopologicalSuspension X`.
- `TauCeti.lsCupLength_topologicalSuspension_le_one`,
  `TauCeti.lsCupLength_topologicalSuspension_eq_zero_iff`,
  `TauCeti.lsCupLength_topologicalSuspension_eq_one_iff`: sharp Lusternik–Schnirelmann cup-length
  bound and reduced-cohomology characterizations on `TopologicalSuspension X`.
- `TauCeti.lsCupLength_topologicalSuspension_sphere_zero_int`,
  `TauCeti.lsCupLength_topologicalSuspension_punit_int`: integral non-vacuity and non-tautology
  witnesses (`lsCupLength (TopologicalSuspension (TopCat.sphere 0)) ℤ = 1` versus
  `lsCupLength (TopologicalSuspension PUnit) ℤ = 0`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Set TauCeti

universe w v u

/-! ### 1. Reduced Mayer–Vietoris connecting morphism in singular cohomology -/

namespace TopCat

section ReducedMayerVietoris

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}}
  {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- **The Mayer–Vietoris connecting morphism in degree `0` annihilates `singularCohomology₀η`.**
The coaugmentation of `U ∩ V` lifts along `biprod.inl` to the coaugmentation of `U` in
`H⁰(U; R, M) ⊞ H⁰(V; R, M)`, which is killed by `singularCohomologyMayerVietorisδ`. -/
@[reassoc (attr := simp)]
lemma singularCohomology₀η_comp_singularCohomologyMayerVietorisδ
    (m : ℕ) (hm : 0 + 1 = m := by lia) :
    (of ↥(U ∩ V)).singularCohomology₀η R k M ≫
      singularCohomologyMayerVietorisδ R k M hU hV hUV 0 m hm = 0 := by
  have h₁ : (of ↥U).singularCohomology₀η R k M ≫ biprod.inl ≫
      singularCohomologyMayerVietorisFromBiprod R k M U V 0 =
      (of ↥(U ∩ V)).singularCohomology₀η R k M := by
    rw [inl_singularCohomologyMayerVietorisFromBiprod, singularCohomology₀η_naturality]
  rw [← h₁, Category.assoc, Category.assoc,
    singularCohomologyMayerVietorisFromBiprod_δ R k M hU hV hUV 0 m hm, comp_zero, comp_zero]

/-- **Reduced Mayer–Vietoris connecting morphism** `H̃ⁿ(U ∩ V; R, M) ⟶ H̃ᵐ(X; R, M)` (`n + 1 = m`)
for an open cover `U ∪ V = Set.univ` of `X`. In degree `n = 0`, it descends from
`TopCat.singularCohomologyMayerVietorisδ` across `cokernel (singularCohomology₀η)`; in positive
degrees `n + 1`, it agrees with `TopCat.singularCohomologyMayerVietorisδ` followed by
`X.reducedSingularCohomologyπ`. -/
def reducedSingularCohomologyMayerVietorisδ :
    (n m : ℕ) → (h : n + 1 = m := by lia) →
      (of ↥(U ∩ V)).reducedSingularCohomology R k M n ⟶ X.reducedSingularCohomology R k M m
  | 0, m, h =>
    cokernel.desc ((of ↥(U ∩ V)).singularCohomology₀η R k M)
      (singularCohomologyMayerVietorisδ R k M hU hV hUV 0 m h)
      (singularCohomology₀η_comp_singularCohomologyMayerVietorisδ R k M hU hV hUV m h) ≫
      X.reducedSingularCohomologyπ R k M m
  | n + 1, m, h =>
    singularCohomologyMayerVietorisδ R k M hU hV hUV (n + 1) m h ≫
      X.reducedSingularCohomologyπ R k M m

/-- Explicit characterization of `TopCat.reducedSingularCohomologyMayerVietorisδ`. -/
lemma reducedSingularCohomologyMayerVietorisδ_def :
    ∀ (n m : ℕ) (h : n + 1 = m),
      reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h =
        match n, h with
        | 0, h =>
          cokernel.desc ((of ↥(U ∩ V)).singularCohomology₀η R k M)
            (singularCohomologyMayerVietorisδ R k M hU hV hUV 0 m h)
            (singularCohomology₀η_comp_singularCohomologyMayerVietorisδ R k M hU hV hUV m h) ≫
            X.reducedSingularCohomologyπ R k M m
        | n + 1, h =>
          singularCohomologyMayerVietorisδ R k M hU hV hUV (n + 1) m h ≫
            X.reducedSingularCohomologyπ R k M m
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

/-- `TopCat.reducedSingularCohomologyMayerVietorisδ` intertwines the quotient projections
`TopCat.reducedSingularCohomologyπ` with `TopCat.singularCohomologyMayerVietorisδ`. -/
@[reassoc (attr := simp)]
lemma reducedSingularCohomologyπ_comp_reducedSingularCohomologyMayerVietorisδ
    (n m : ℕ) (h : n + 1 = m := by lia) :
    (of ↥(U ∩ V)).reducedSingularCohomologyπ R k M n ≫
      reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h =
    singularCohomologyMayerVietorisδ R k M hU hV hUV n m h ≫
      X.reducedSingularCohomologyπ R k M m := by
  cases n with
  | zero =>
    rw [reducedSingularCohomologyπ_zero]
    exact cokernel.π_desc_assoc _ _ _ _
  | succ n =>
    rw [reducedSingularCohomologyπ_succ]
    exact Category.id_comp _

/-- **Naturality of the reduced Mayer–Vietoris connecting morphism** under continuous maps
`f : X ⟶ Y` carrying `U` into `U'` and `V` into `V'`. -/
@[reassoc]
lemma reducedSingularCohomologyMayerVietorisδ_naturality
    {Y : TopCat.{w}} {U' V' : Set Y} (hU' : IsOpen U') (hV' : IsOpen V')
    (hUV' : U' ∪ V' = Set.univ) (f : X ⟶ Y) (hfU : MapsTo f U U') (hfV : MapsTo f V V')
    (n m : ℕ) (h : n + 1 = m := by lia) :
    reducedSingularCohomologyMayerVietorisδ R k M hU' hV' hUV' n m h ≫
        TopCat.reducedSingularCohomologyMap f m =
      TopCat.reducedSingularCohomologyMap
          (ofHom ⟨(hfU.inter_inter hfV).restrict, f.hom.continuous.restrict (hfU.inter_inter hfV)⟩)
          n ≫
        reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h := by
  rw [← cancel_epi ((of ↥(U' ∩ V')).reducedSingularCohomologyπ R k M n),
    reducedSingularCohomologyπ_comp_reducedSingularCohomologyMayerVietorisδ_assoc R k M
      hU' hV' hUV' n m h,
    ← TopCat.reducedSingularCohomologyπ_naturality,
    ← TopCat.reducedSingularCohomologyπ_naturality_assoc,
    reducedSingularCohomologyπ_comp_reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h,
    reassoc_of% singularCohomologyMayerVietorisδ_naturality R k M hU hV hUV hU' hV' hUV' f hfU hfV
      n m h]

/-- **Epimorphism criterion for `TopCat.reducedSingularCohomologyMayerVietorisδ`**: if `U` and `V`
have vanishing reduced singular cohomology in degree `m` (`n + 1 = m`), then
`reducedSingularCohomologyMayerVietorisδ` is an epimorphism. -/
theorem epi_reducedSingularCohomologyMayerVietorisδ {n m : ℕ} (h : n + 1 = m := by lia)
    (hU₁ : IsZero ((of ↥U).reducedSingularCohomology R k M m))
    (hV₁ : IsZero ((of ↥V).reducedSingularCohomology R k M m)) :
    Epi (reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h) := by
  subst h
  have hB : IsZero ((of ↥U).singularCohomology R k M (n + 1) ⊞
      (of ↥V).singularCohomology R k M (n + 1)) :=
    (biprod_isZero_iff _ _).2 ⟨hU₁, hV₁⟩
  have : Epi (singularCohomologyMayerVietorisδ R k M hU hV hUV n (n + 1) rfl) :=
    (singularCohomologyMayerVietoris_exact₁ R k M hU hV hUV n (n + 1) rfl).epi_f (hB.eq_of_tgt _ _)
  have : Epi ((of ↥(U ∩ V)).reducedSingularCohomologyπ R k M n ≫
      reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n (n + 1) rfl) := by
    rw [reducedSingularCohomologyπ_comp_reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n
      (n + 1) rfl]
    exact epi_comp _ _
  exact epi_of_epi ((of ↥(U ∩ V)).reducedSingularCohomologyπ R k M n) _

/-- **Monomorphism criterion for `TopCat.reducedSingularCohomologyMayerVietorisδ`**: if `U` and `V`
have vanishing reduced singular cohomology in degree `n` (`n + 1 = m`), then
`reducedSingularCohomologyMayerVietorisδ` is a monomorphism (valid unconditionally, including when
`U`, `V`, or `U ∩ V` is empty). -/
theorem mono_reducedSingularCohomologyMayerVietorisδ {n m : ℕ} (h : n + 1 = m := by lia)
    (hU₀ : IsZero ((of ↥U).reducedSingularCohomology R k M n))
    (hV₀ : IsZero ((of ↥V).reducedSingularCohomology R k M n)) :
    Mono (reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h) := by
  subst h
  cases n with
  | zero =>
    rcases isEmpty_or_nonempty ↥U with hUe | _
    · have : IsEmpty ↥(U ∩ V) := ⟨fun x ↦ hUe.false ⟨x.1, x.2.1⟩⟩
      have hz := isZero_reducedSingularCohomology_of_isEmpty R k M (of ↥(U ∩ V)) 0
      exact ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩
    rcases isEmpty_or_nonempty ↥V with hVe | _
    · have : IsEmpty ↥(U ∩ V) := ⟨fun x ↦ hVe.false ⟨x.1, x.2.2⟩⟩
      have hz := isZero_reducedSingularCohomology_of_isEmpty R k M (of ↥(U ∩ V)) 0
      exact ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩
    have hηU : Epi ((of ↥U).singularCohomology₀η R k M) :=
      ((of ↥U).exact_singularCohomology₀ShortComplex R k M).epi_f (hU₀.eq_of_tgt _ _)
    have hηV : Epi ((of ↥V).singularCohomology₀η R k M) :=
      ((of ↥V).exact_singularCohomology₀ShortComplex R k M).epi_f (hV₀.eq_of_tgt _ _)
    let eB := biprod.map ((of ↥U).singularCohomology₀η R k M) ((of ↥V).singularCohomology₀η R k M)
    have : Epi eB := inferInstance
    have hfac : eB ≫ singularCohomologyMayerVietorisFromBiprod R k M U V 0 =
        biprod.desc (𝟙 _) (-𝟙 _) ≫ (of ↥(U ∩ V)).singularCohomology₀η R k M := by
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, inl_singularCohomologyMayerVietorisFromBiprod,
          singularCohomology₀η_naturality, biprod.inl_desc_assoc, Category.id_comp]
      · rw [biprod.inr_map_assoc, inr_singularCohomologyMayerVietorisFromBiprod,
          Preadditive.comp_neg, singularCohomology₀η_naturality, biprod.inr_desc_assoc,
          Preadditive.neg_comp, Category.id_comp]
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    let d := reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV 0 1 rfl
    have hdiff : d (x - y) = 0 := by
      change d x = d y at hxy
      rw [map_sub, sub_eq_zero]
      exact hxy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
      ((of ↥(U ∩ V)).reducedSingularCohomologyπ R k M 0)).1 inferInstance (x - y)
    have hδz : singularCohomologyMayerVietorisδ R k M hU hV hUV 0 1 rfl z = 0 := by
      have hπd : (of ↥(U ∩ V)).reducedSingularCohomologyπ R k M 0 ≫ d =
          singularCohomologyMayerVietorisδ R k M hU hV hUV 0 1 rfl :=
        (reducedSingularCohomologyπ_comp_reducedSingularCohomologyMayerVietorisδ
          R k M hU hV hUV 0 1 rfl).trans (Category.comp_id _)
      exact (ConcreteCategory.congr_hom hπd z).symm.trans ((congrArg d hz).trans hdiff)
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (singularCohomologyMayerVietoris_exact₃ R k M hU hV hUV 0 1 rfl) z hδz
    obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective eB).1 inferInstance w
    have hπz : (of ↥(U ∩ V)).reducedSingularCohomologyπ R k M 0 z = 0 := by
      rw [← hw]
      have hkill : eB ≫ singularCohomologyMayerVietorisFromBiprod R k M U V 0 ≫
          (of ↥(U ∩ V)).reducedSingularCohomologyπ R k M 0 = 0 := by
        rw [reassoc_of% hfac, singularCohomology₀η_comp_reducedSingularCohomologyπ, comp_zero]
      exact ConcreteCategory.congr_hom hkill u
    exact sub_eq_zero.mp (hz.symm.trans hπz)
  | succ n =>
    have hB : IsZero ((of ↥U).singularCohomology R k M (n + 1) ⊞
        (of ↥V).singularCohomology R k M (n + 1)) :=
      (biprod_isZero_iff _ _).2 ⟨hU₀, hV₀⟩
    have : Mono (singularCohomologyMayerVietorisδ R k M hU hV hUV (n + 1) (n + 2) rfl) :=
      (singularCohomologyMayerVietoris_exact₃ R k M hU hV hUV (n + 1) (n + 2) rfl).mono_g
        (hB.eq_of_src _ _)
    have heq : reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV (n + 1) (n + 2) rfl =
        singularCohomologyMayerVietorisδ R k M hU hV hUV (n + 1) (n + 2) rfl :=
      Category.comp_id _
    rwa [heq]

/-- **Isomorphism criterion for `TopCat.reducedSingularCohomologyMayerVietorisδ`**: if `U` and `V`
have vanishing reduced singular cohomology in degrees `n` and `m` (`n + 1 = m`), then
`reducedSingularCohomologyMayerVietorisδ : H̃ⁿ(U ∩ V; R, M) ⟶ H̃ᵐ(X; R, M)` is an isomorphism
(unconditionally, whether `U ∩ V` is nonempty or empty). -/
theorem isIso_reducedSingularCohomologyMayerVietorisδ {n m : ℕ} (h : n + 1 = m := by lia)
    (hU₀ : IsZero ((of ↥U).reducedSingularCohomology R k M n))
    (hV₀ : IsZero ((of ↥V).reducedSingularCohomology R k M n))
    (hU₁ : IsZero ((of ↥U).reducedSingularCohomology R k M m))
    (hV₁ : IsZero ((of ↥V).reducedSingularCohomology R k M m)) :
    IsIso (reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h) := by
  have := mono_reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV h hU₀ hV₀
  have := epi_reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV h hU₁ hV₁
  exact isIso_of_mono_of_epi _

/-- **The reduced Mayer–Vietoris connecting morphism in singular cohomology is an isomorphism for
any open cover by two contractible subsets** `U` and `V` in every degree `n` (including when
`U ∩ V = ∅`). -/
instance isIso_reducedSingularCohomologyMayerVietorisδ_of_contractible
    [ContractibleSpace ↥U] [ContractibleSpace ↥V] (n m : ℕ) (h : n + 1 = m := by lia) :
    IsIso (reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV n m h) :=
  isIso_reducedSingularCohomologyMayerVietorisδ R k M hU hV hUV h
    (isZero_reducedSingularCohomology_of_contractibleSpace R k M (of ↥U) n)
    (isZero_reducedSingularCohomology_of_contractibleSpace R k M (of ↥V) n)
    (isZero_reducedSingularCohomology_of_contractibleSpace R k M (of ↥U) m)
    (isZero_reducedSingularCohomology_of_contractibleSpace R k M (of ↥V) m)

end ReducedMayerVietoris

end TopCat

/-! ### 2. Cohomological suspension and iterated suspension isomorphisms -/

namespace TauCeti

section SuspensionCohomologyIso

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- Whenever `X` is nonempty, `TopologicalSuspension X` is path-connected and its reduced zeroth
singular cohomology `H̃⁰(ΣX; R, M)` vanishes. -/
theorem isZero_reducedSingularCohomology_zero_topologicalSuspension
    (X : Type w) [TopologicalSpace X] [Nonempty X] :
    IsZero ((TopCat.of (TopologicalSuspension X)).reducedSingularCohomology R k M 0) :=
  isZero_reducedSingularCohomology_zero R k M (TopCat.of (TopologicalSuspension X))

private lemma discreteTopology_topologicalSuspension_of_isEmpty
    (X : Type w) [TopologicalSpace X] [IsEmpty X] :
    DiscreteTopology (TopologicalSuspension X) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro S
  rw [TopologicalSuspension.isOpen_iff_preimage]
  exact isOpen_discrete _

/-- When `X` is empty, the north and south poles of `TopologicalSuspension X` lie in distinct
path components. -/
lemma zerothHomotopy_south_ne_north_of_isEmpty
    (X : Type w) [TopologicalSpace X] [IsEmpty X] :
    @ZerothHomotopy.mk (TopologicalSuspension X) _ (TopologicalSuspension.south X) ≠
      @ZerothHomotopy.mk (TopologicalSuspension X) _ (TopologicalSuspension.north X) :=
  have := discreteTopology_topologicalSuspension_of_isEmpty X
  fun hc ↦ TopologicalSuspension.south_ne_north
    (ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace hc)

@[instance_reducible]
private def zerothHomotopySuspEmptyUnique
    (X : Type w) [TopologicalSpace X] [IsEmpty X] :
    Unique {c : ZerothHomotopy (TopCat.of (TopologicalSuspension X)) //
      c ≠ ZerothHomotopy.mk
        (TopologicalSuspension.north X : TopCat.of (TopologicalSuspension X))} where
  default := ⟨ZerothHomotopy.mk
      (TopologicalSuspension.south X : TopCat.of (TopologicalSuspension X)),
    zerothHomotopy_south_ne_north_of_isEmpty X⟩
  uniq := by
    rintro ⟨c, hc⟩
    induction c with
    | mk z =>
      induction z using TopologicalSuspension.ind with
      | hnorth => exact (hc rfl).elim
      | hsouth => rfl
      | hmerid q => exact isEmptyElim q.2

/-- **Empty-space contrast in degree zero**: when `X` is empty, `TopologicalSuspension X` consists
of two discrete poles `{north X, south X}`, so `H̃⁰(ΣX; R, M)` is `k`-linearly isomorphic to
`R ⟶ M` via evaluation at the south pole modulo the north pole. -/
def topologicalSuspensionReducedCohomologyZeroEmptyEquiv
    (X : Type w) [TopologicalSpace X] [IsEmpty X] :
    (TopCat.of (TopologicalSuspension X)).reducedSingularCohomology R k M 0 ≃ₗ[k] (R ⟶ M) :=
  let _ : Unique {c : ZerothHomotopy (TopCat.of (TopologicalSuspension X)) //
      c ≠ ZerothHomotopy.mk
        (TopologicalSuspension.north X : TopCat.of (TopologicalSuspension X))} :=
    zerothHomotopySuspEmptyUnique X
  (reducedSingularCohomology₀Equiv R k M
    (TopologicalSuspension.north X : TopCat.of (TopologicalSuspension X))).trans
    (LinearEquiv.funUnique _ k (R ⟶ M))

/-- Explicit characterization of `TauCeti.topologicalSuspensionReducedCohomologyZeroEmptyEquiv` on
quotient classes via `TauCeti.reducedSingularCohomology₀Equiv`. -/
lemma topologicalSuspensionReducedCohomologyZeroEmptyEquiv_def
    (X : Type w) [TopologicalSpace X] [IsEmpty X]
    (β : (TopCat.of (TopologicalSuspension X)).reducedSingularCohomology R k M 0) :
    topologicalSuspensionReducedCohomologyZeroEmptyEquiv R k M X β =
      reducedSingularCohomology₀Equiv R k M
        (TopologicalSuspension.north X : TopCat.of (TopologicalSuspension X)) β
        ⟨ZerothHomotopy.mk
          (TopologicalSuspension.south X : TopCat.of (TopologicalSuspension X)),
          zerothHomotopy_south_ne_north_of_isEmpty X⟩ := (rfl)

/-- For empty `X`, applying `topologicalSuspensionReducedCohomologyZeroEmptyEquiv` to the
reduced projection of `α ∈ H⁰(ΣX; R, M)` computes the difference between its values at the south
and north poles. -/
@[simp, grind =]
lemma topologicalSuspensionReducedCohomologyZeroEmptyEquiv_π_apply
    (X : Type w) [TopologicalSpace X] [IsEmpty X]
    (α : (TopCat.of (TopologicalSuspension X)).singularCohomology R k M 0) :
    topologicalSuspensionReducedCohomologyZeroEmptyEquiv R k M X
      ((TopCat.of (TopologicalSuspension X)).reducedSingularCohomologyπ R k M 0 α) =
      (TopCat.of (TopologicalSuspension X)).singularCohomology₀Equiv R k M α
        (ZerothHomotopy.mk
          (TopologicalSuspension.south X : TopCat.of (TopologicalSuspension X))) -
        (TopCat.of (TopologicalSuspension X)).singularCohomology₀Eval R k M
          (TopologicalSuspension.north X : TopCat.of (TopologicalSuspension X)) α := by
  let c : {c : ZerothHomotopy (TopCat.of (TopologicalSuspension X)) //
      c ≠ ZerothHomotopy.mk
        (TopologicalSuspension.north X : TopCat.of (TopologicalSuspension X))} :=
    ⟨ZerothHomotopy.mk
      (TopologicalSuspension.south X : TopCat.of (TopologicalSuspension X)),
      zerothHomotopy_south_ne_north_of_isEmpty X⟩
  exact reducedSingularCohomology₀Equiv_π_apply R k M
    (TopologicalSuspension.north X : TopCat.of (TopologicalSuspension X)) α c

/-- **Natural Mayer–Vietoris suspension isomorphism in reduced singular cohomology**:
`σ_Xⁿ : H̃ⁿ(X; R, M) ≅ H̃ⁿ⁺¹(ΣX; R, M)`, valid unconditionally for every topological space `X`
(including `X = ∅`) and every degree `n : ℕ`. -/
def topologicalSuspensionReducedCohomologyIso
    (X : Type w) [TopologicalSpace X] (n : ℕ) :
    (TopCat.of X).reducedSingularCohomology R k M n ≅
      (TopCat.of (TopologicalSuspension X)).reducedSingularCohomology R k M (n + 1) :=
  let δ := TopCat.reducedSingularCohomologyMayerVietorisδ R k M
    (X := TopCat.of (TopologicalSuspension X))
    (TopologicalSuspension.isOpen_upperCap X)
    (TopologicalSuspension.isOpen_lowerCap X)
    (TopologicalSuspension.upperCap_union_lowerCap X) n (n + 1) rfl
  have hδ : IsIso δ :=
    @TopCat.isIso_reducedSingularCohomologyMayerVietorisδ_of_contractible _ _ _ _ R k _ _ M
      (TopCat.of (TopologicalSuspension X))
      (TopologicalSuspension.upperCap X) (TopologicalSuspension.lowerCap X)
      (TopologicalSuspension.isOpen_upperCap X) (TopologicalSuspension.isOpen_lowerCap X)
      (TopologicalSuspension.upperCap_union_lowerCap X)
      (inferInstanceAs (ContractibleSpace (TopologicalSuspension.upperCap X)))
      (inferInstanceAs (ContractibleSpace (TopologicalSuspension.lowerCap X)))
      n (n + 1) rfl
  (openIntervalProdHomotopyEquiv X).reducedSingularCohomologyIso R k M n ≪≫
    (reducedSingularCohomologyFunctor R k M n).mapIso
      (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph X)).op ≪≫
    @asIso _ _ _ _ δ hδ

/-- Explicit formula for the forward morphism `(topologicalSuspensionReducedCohomologyIso).hom`. -/
lemma topologicalSuspensionReducedCohomologyIso_hom
    (X : Type w) [TopologicalSpace X] (n : ℕ) :
    (topologicalSuspensionReducedCohomologyIso R k M X n).hom =
      TopCat.reducedSingularCohomologyMap
          (TopCat.ofHom (openIntervalProdHomotopyEquiv X).toFun) n ≫
        TopCat.reducedSingularCohomologyMap
          (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph X)).hom n ≫
        TopCat.reducedSingularCohomologyMayerVietorisδ R k M
          (X := TopCat.of (TopologicalSuspension X))
          (TopologicalSuspension.isOpen_upperCap X)
          (TopologicalSuspension.isOpen_lowerCap X)
          (TopologicalSuspension.upperCap_union_lowerCap X) n (n + 1) rfl := by
  simp only [topologicalSuspensionReducedCohomologyIso, Iso.trans_hom,
    ContinuousMap.HomotopyEquiv.reducedSingularCohomologyIso_hom]
  rfl

/-- **Unconditional naturality of the cohomological suspension isomorphism**: for every continuous
map `f : C(X, Y)` (including when `X` or `Y` is empty) and every degree `n : ℕ`,
`(Σf̃)^* ∘ σ_Yⁿ = σ_Xⁿ ∘ f̃^*`. -/
@[reassoc]
theorem topologicalSuspensionReducedCohomologyIso_hom_naturality
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (topologicalSuspensionReducedCohomologyIso R k M Y n).hom ≫
        TopCat.reducedSingularCohomologyMap (TopCat.ofHom (TopologicalSuspension.map f)) (n + 1) =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom f) n ≫
        (topologicalSuspensionReducedCohomologyIso R k M X n).hom := by
  let g : TopCat.of (TopologicalSuspension X) ⟶ TopCat.of (TopologicalSuspension Y) :=
    TopCat.ofHom (TopologicalSuspension.map f)
  have hU : MapsTo g (TopologicalSuspension.upperCap X) (TopologicalSuspension.upperCap Y) :=
    TopologicalSuspension.mapsTo_map_upperCap f
  have hV : MapsTo g (TopologicalSuspension.lowerCap X) (TopologicalSuspension.lowerCap Y) :=
    TopologicalSuspension.mapsTo_map_lowerCap f
  rw [topologicalSuspensionReducedCohomologyIso_hom, topologicalSuspensionReducedCohomologyIso_hom,
    Category.assoc, Category.assoc,
    TopCat.reducedSingularCohomologyMayerVietorisδ_naturality R k M
      (TopologicalSuspension.isOpen_upperCap X)
      (TopologicalSuspension.isOpen_lowerCap X)
      (TopologicalSuspension.upperCap_union_lowerCap X)
      (TopologicalSuspension.isOpen_upperCap Y)
      (TopologicalSuspension.isOpen_lowerCap Y)
      (TopologicalSuspension.upperCap_union_lowerCap Y)
      g hU hV n (n + 1) rfl]
  have hproj : (TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (openIntervalProdHomotopyEquiv Y).toFun) n ≫
      TopCat.reducedSingularCohomologyMap
        (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph Y)).hom n) ≫
      TopCat.reducedSingularCohomologyMap
        (TopCat.ofHom ⟨(hU.inter_inter hV).restrict,
          g.hom.continuous.restrict (hU.inter_inter hV)⟩) n =
      (TopCat.reducedSingularCohomologyMap (TopCat.ofHom f) n ≫
        TopCat.reducedSingularCohomologyMap
          (TopCat.ofHom (openIntervalProdHomotopyEquiv X).toFun) n) ≫
        TopCat.reducedSingularCohomologyMap
          (TopCat.isoOfHomeo (TopologicalSuspension.capInterHomeomorph X)).hom n := by
    simp only [← TopCat.reducedSingularCohomologyMap_comp]
    exact congrArg (fun h ↦ TopCat.reducedSingularCohomologyMap (R := R) (k := k) (M := M) h n)
      (TopologicalSuspension.openIntervalProdHomotopyEquiv_comp_capInterHomeomorph_map f)
  rw [← Category.assoc, ← Category.assoc, hproj, Category.assoc, Category.assoc]

/-- **Iterated Mayer–Vietoris suspension isomorphism in reduced singular cohomology**:
`σ_{X, m}ⁿ : H̃ⁿ(X; R, M) ≅ H̃ⁿ⁺ᵐ(ΣᵐX; R, M)` for all `n, m : ℕ` and every topological space `X`. -/
def iteratedTopologicalSuspensionReducedCohomologyIso
    (X : Type w) [TopologicalSpace X] (n : ℕ) :
    ∀ m : ℕ,
      (TopCat.of X).reducedSingularCohomology R k M n ≅
        (TopCat.of (TopologicalSuspension.iter m X)).reducedSingularCohomology R k M (n + m)
  | 0 => Iso.refl _
  | m + 1 =>
    iteratedTopologicalSuspensionReducedCohomologyIso X n m ≪≫
      topologicalSuspensionReducedCohomologyIso R k M (TopologicalSuspension.iter m X) (n + m)

/-- Explicit recursive characterization of
`TauCeti.iteratedTopologicalSuspensionReducedCohomologyIso`. -/
lemma iteratedTopologicalSuspensionReducedCohomologyIso_def
    (X : Type w) [TopologicalSpace X] (n : ℕ) :
    ∀ m : ℕ,
      iteratedTopologicalSuspensionReducedCohomologyIso R k M X n m =
        match m with
        | 0 => Iso.refl _
        | m + 1 =>
          iteratedTopologicalSuspensionReducedCohomologyIso R k M X n m ≪≫
            topologicalSuspensionReducedCohomologyIso R k M
              (TopologicalSuspension.iter m X) (n + m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Zero-step iterated suspension isomorphism is the identity isomorphism on
`H̃ⁿ(X; R, M)`. -/
@[simp, grind =]
lemma iteratedTopologicalSuspensionReducedCohomologyIso_zero
    (X : Type w) [TopologicalSpace X] (n : ℕ) :
    iteratedTopologicalSuspensionReducedCohomologyIso R k M X n 0 = Iso.refl _ := (rfl)

/-- The `(m + 1)`-fold iterated suspension isomorphism composes the `m`-fold isomorphism with one
additional Mayer–Vietoris suspension isomorphism. -/
@[simp, grind =]
lemma iteratedTopologicalSuspensionReducedCohomologyIso_succ
    (X : Type w) [TopologicalSpace X] (n m : ℕ) :
    iteratedTopologicalSuspensionReducedCohomologyIso R k M X n (m + 1) =
      iteratedTopologicalSuspensionReducedCohomologyIso R k M X n m ≪≫
        topologicalSuspensionReducedCohomologyIso R k M
          (TopologicalSuspension.iter m X) (n + m) := (rfl)

/-- **Naturality of the iterated cohomological suspension isomorphism** under continuous maps
`f : C(X, Y)` for all `n, m : ℕ`. -/
@[reassoc]
theorem iteratedTopologicalSuspensionReducedCohomologyIso_hom_naturality
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n m : ℕ) :
    (iteratedTopologicalSuspensionReducedCohomologyIso R k M Y n m).hom ≫
        TopCat.reducedSingularCohomologyMap
          (TopCat.ofHom (TopologicalSuspension.iterMap m f)) (n + m) =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom f) n ≫
        (iteratedTopologicalSuspensionReducedCohomologyIso R k M X n m).hom := by
  induction m with
  | zero =>
    change 𝟙 _ ≫ TopCat.reducedSingularCohomologyMap (TopCat.ofHom f) n =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom f) n ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  | succ m ih =>
    change ((iteratedTopologicalSuspensionReducedCohomologyIso R k M Y n m).hom ≫
          (topologicalSuspensionReducedCohomologyIso R k M
            (TopologicalSuspension.iter m Y) (n + m)).hom) ≫
        TopCat.reducedSingularCohomologyMap
          (TopCat.ofHom (TopologicalSuspension.map (TopologicalSuspension.iterMap m f)))
          ((n + m) + 1) =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom f) n ≫
        ((iteratedTopologicalSuspensionReducedCohomologyIso R k M X n m).hom ≫
          (topologicalSuspensionReducedCohomologyIso R k M
            (TopologicalSuspension.iter m X) (n + m)).hom)
    rw [Category.assoc, topologicalSuspensionReducedCohomologyIso_hom_naturality,
      ← Category.assoc, ih, Category.assoc]

end SuspensionCohomologyIso

end TauCeti

/-! ### 3. Vanishing of suspension cup products and Lusternik–Schnirelmann cup length -/

namespace TopCat

section SuspensionCupVanishing

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N L : C}

/-- **Identical vanishing of positive-degree cup products on unreduced suspensions.** In any
`k`-linear abelian monoidal category `C` with coproducts in universe `w`, for every topological
space `X : Type w`, all positive degrees `p ≠ 0` and `q ≠ 0` (`p + q = n`), and all singular
cohomology classes `α ∈ Hᵖ(ΣX; R, M)` and `β ∈ H^q(ΣX; S, N)`, the cup product `α ⌣ β` vanishes:
`α` restricts to `0` on the contractible open upper cap `U_+` and `β` restricts to `0` on the
contractible open lower cap `U_-`. -/
theorem singularCup_topologicalSuspension_eq_zero
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {X : Type w} [TopologicalSpace X]
    (p q n : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (h : p + q = n)
    (α : (TopCat.of (TopologicalSuspension X)).singularCohomology R k M p)
    (β : (TopCat.of (TopologicalSuspension X)).singularCohomology S k N q) :
    (TopCat.of (TopologicalSuspension X)).singularCup k u μ p q n h α β = 0 := by
  have : ContractibleSpace
      (TopPair.ofSubset (X := TopCat.of (TopologicalSuspension X))
        (TopologicalSuspension.upperCap X)).snd :=
    inferInstanceAs (ContractibleSpace (TopologicalSuspension.upperCap X))
  have : ContractibleSpace
      (TopPair.ofSubset (X := TopCat.of (TopologicalSuspension X))
        (TopologicalSuspension.lowerCap X)).snd :=
    inferInstanceAs (ContractibleSpace (TopologicalSuspension.lowerCap X))
  have hU : IsZero ((TopPair.ofSubset (X := TopCat.of (TopologicalSuspension X))
      (TopologicalSuspension.upperCap X)).snd.singularCohomology R k M p) :=
    isZero_singularCohomology_of_contractibleSpace R k M _ hp
  have hV : IsZero ((TopPair.ofSubset (X := TopCat.of (TopologicalSuspension X))
      (TopologicalSuspension.lowerCap X)).snd.singularCohomology S k N q) :=
    isZero_singularCohomology_of_contractibleSpace S k N _ hq
  exact singularCup_eq_zero_of_isOpen_cover_restrict_eq_zero k u μ
    (TopologicalSuspension.isOpen_upperCap X)
    (TopologicalSuspension.isOpen_lowerCap X)
    (TopologicalSuspension.upperCap_union_lowerCap X)
    p q n h
    (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hU) _ 0)
    (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hV) _ 0)

end SuspensionCupVanishing

section SuspensionCupPow

attribute [local instance high] ModuleCat.hasColimitsOfShape

/-- Over any commutative ring `k`, every positive-degree singular cohomology class
`α ∈ Hᵖ(ΣX; k)` (`p ≠ 0`) has vanishing cup square `singularCupPow k α 2 = 0`. -/
@[grind =]
theorem singularCupPow_two_topologicalSuspension_eq_zero
    (k : Type w) [CommRing k] {X : Type w} [TopologicalSpace X] {p : ℕ} (hp : p ≠ 0)
    (α : (TopCat.of (TopologicalSuspension X)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    (TopCat.of (TopologicalSuspension X)).singularCupPow k α 2 = 0 := by
  have hp1 : p * 1 ≠ 0 := by simpa only [mul_one] using hp
  rw [singularCupPow_succ]
  exact singularCup_topologicalSuspension_eq_zero k (λ_ _).inv (λ_ _).hom
    p (p * 1) (p * 2) hp hp1 (Nat.add_comm p (p * 1)) α _

end SuspensionCupPow

end TopCat

namespace TauCeti

section SuspensionCupLength

attribute [local instance high] ModuleCat.hasColimitsOfShape

variable {X : Type w} [TopologicalSpace X] {k : Type w} [CommRing k]

/-- **Sharp upper bound on the Lusternik–Schnirelmann cup length of an unreduced suspension**:
for every topological space `X` and every commutative ring `k`,
`lsCupLength (TopologicalSuspension X) k ≤ 1`. -/
theorem lsCupLength_topologicalSuspension_le_one :
    lsCupLength (TopologicalSuspension X) k ≤ 1 := by
  refine lsCupLength_le_iff.mpr fun n d x hx hx0 ↦ ?_
  cases hx with
  | single _ _ => exact le_rfl
  | @cup m p q d hp h a y hy =>
    exact (hx0 (TopCat.singularCup_topologicalSuspension_eq_zero k (λ_ _).inv (λ_ _).hom
      p q d hp hy.degree_ne_zero h a y)).elim

/-- **Vanishing characterization of suspension cup length**: over any commutative ring `k`,
`lsCupLength (TopologicalSuspension X) k = 0` if and only if every reduced singular cohomology
group `H̃ⁿ(X; k)` (`n : ℕ`) vanishes. -/
theorem lsCupLength_topologicalSuspension_eq_zero_iff :
    lsCupLength (TopologicalSuspension X) k = 0 ↔
      ∀ n : ℕ, IsZero ((TopCat.of X).reducedSingularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) := by
  rw [lsCupLength_eq_zero_iff]
  refine ⟨fun h n ↦ ?_, fun h p hp a ↦ ?_⟩
  · have hz : IsZero ((TopCat.of (TopologicalSuspension X)).reducedSingularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (n + 1)) := by
      rw [IsZero.iff_id_eq_zero]
      refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
      exact h (n + 1) n.succ_ne_zero a
    exact hz.of_iso (topologicalSuspensionReducedCohomologyIso
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) X n)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp
    have hz : IsZero ((TopCat.of (TopologicalSuspension X)).reducedSingularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (n + 1)) :=
      (h n).of_iso (topologicalSuspensionReducedCohomologyIso
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) X n).symm
    exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) a 0

/-- **Unit characterization of suspension cup length**: over any commutative ring `k`,
`lsCupLength (TopologicalSuspension X) k = 1` if and only if there exists `n : ℕ` such that
`H̃ⁿ(X; k)` is nonzero. -/
theorem lsCupLength_topologicalSuspension_eq_one_iff :
    lsCupLength (TopologicalSuspension X) k = 1 ↔
      ∃ n : ℕ, ¬ IsZero ((TopCat.of X).reducedSingularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) := by
  have hle : lsCupLength (TopologicalSuspension X) k ≤ 1 :=
    lsCupLength_topologicalSuspension_le_one
  have h01 : lsCupLength (TopologicalSuspension X) k = 1 ↔
      lsCupLength (TopologicalSuspension X) k ≠ 0 :=
    ⟨fun h ↦ by rw [h]; exact one_ne_zero,
      fun h0 ↦ le_antisymm hle (Order.one_le_iff_ne_zero.mpr h0)⟩
  rw [h01, Ne, lsCupLength_topologicalSuspension_eq_zero_iff]
  push Not
  rfl

end SuspensionCupLength

/-! ### 4. Integral suspension cup-length witnesses -/

section SuspensionWitnesses

attribute [local instance high] ModuleCat.hasColimitsOfShape

private lemma lsCupLength_topologicalSuspension_sphere_zero_of_nontrivial
    (k : Type w) [CommRing k] [Nontrivial k] :
    lsCupLength (TopologicalSuspension (TopCat.sphere.{w} 0)) k = 1 := by
  rw [lsCupLength_topologicalSuspension_eq_one_iff]
  refine ⟨0, fun hz ↦ ?_⟩
  let p : Metric.sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin 1))) 1 :=
    ⟨EuclideanSpace.single (ULift.up 0) 1, by simp⟩
  let x₀ : TopCat.diskBoundary.{w} 1 := (diskBoundaryHomeomorph.{w} 1).symm p
  let x₁ : TopCat.diskBoundary.{w} 1 := (diskBoundaryHomeomorph.{w} 1).symm (-p)
  have hx : @ZerothHomotopy.mk (TopCat.of ↥(TopCat.sphere.{w} 0)) _ x₁ ≠
      @ZerothHomotopy.mk (TopCat.of ↥(TopCat.sphere.{w} 0)) _ x₀ := fun h ↦ by
    have hdb : ZerothHomotopy.mk x₁ = ZerothHomotopy.mk x₀ := h
    have h' := congrArg (diskBoundaryHomeomorph.{w} 1).zerothHomotopyCongr hdb
    rw [Homeomorph.zerothHomotopyCongr_mk, Homeomorph.zerothHomotopyCongr_mk,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h'
    exact zerothHomotopy_mk_neg_ne (finrank_euclideanSpace_ulift_fin 1) p h'
  let e := reducedSingularCohomology₀Equiv (X := TopCat.of ↥(TopCat.sphere.{w} 0))
    (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) x₀
  have : Subsingleton ((TopCat.of ↥(TopCat.sphere.{w} 0)).reducedSingularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :=
    ModuleCat.subsingleton_of_isZero hz
  have h01 : e.symm 0 = e.symm (fun _ ↦ 𝟙 (𝟙_ (ModuleCat.{w} k))) := Subsingleton.elim _ _
  have h' := congrFun (e.symm.injective h01)
    ⟨@ZerothHomotopy.mk (TopCat.of ↥(TopCat.sphere.{w} 0)) _ x₁, hx⟩
  exact zero_ne_one (α := k) (ConcreteCategory.congr_hom h' (1 : k))

private lemma lsCupLength_topologicalSuspension_of_contractibleSpace
    {X : Type w} [TopologicalSpace X] [ContractibleSpace X] (k : Type w) [CommRing k] :
    lsCupLength (TopologicalSuspension X) k = 0 := by
  rw [lsCupLength_topologicalSuspension_eq_zero_iff]
  intro n
  exact isZero_reducedSingularCohomology_of_contractibleSpace
    (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (TopCat.of X) n

/-- **Positive suspension cup-length witness over `ℤ`**: `ΣS⁰` has integral Lusternik–Schnirelmann
cup length `1`, attaining `lsCupLength_topologicalSuspension_le_one` because `H̃⁰(S⁰; ℤ) ≠ 0`. -/
theorem lsCupLength_topologicalSuspension_sphere_zero_int :
    lsCupLength (TopologicalSuspension (TopCat.sphere.{0} 0)) ℤ = 1 :=
  lsCupLength_topologicalSuspension_sphere_zero_of_nontrivial ℤ

/-- **Contrast suspension cup-length witness over `ℤ`**: the suspension `ΣPUnit` of a one-point
space has integral Lusternik–Schnirelmann cup length `0`, because `PUnit` is contractible and has
vanishing reduced singular cohomology in all degrees. -/
theorem lsCupLength_topologicalSuspension_punit_int :
    lsCupLength (TopologicalSuspension PUnit.{1}) ℤ = 0 :=
  lsCupLength_topologicalSuspension_of_contractibleSpace ℤ

end SuspensionWitnesses

end TauCeti
