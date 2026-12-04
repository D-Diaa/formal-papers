module

public import PaperLib.Analysis.Microlocal.EllipticRegularity
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.LineDeriv
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Cotangent Cones, Open-Cone Closure Transfer, and Residual Wavefront Calculus

This module develops reusable microlocal calculus on punctured cotangent bundles and Euclidean
domains:

1. **Punctured cotangent bundles, cotangent cones, and open-cone closure transfer
   (`namespace TauCeti.CotangentBundle`)**:
   - `TauCeti.CotangentBundle.punctured I M`: nonzero covectors
     `{p : CotangentBundle I M | p.2 ≠ 0}`
     and `TauCeti.CotangentBundle.IsCone`: subsets of `punctured I M` stable under positive real
     fiber scaling, closed under intersections, unions, and arbitrary indexed unions.
   - `TauCeti.CotangentBundle.closure_inter_open_eq` and
     `TauCeti.CotangentBundle.closure_iUnion_inter_open_eq_of_equiv`: for any open cone `Γ`,
     compatibility of an indexed family of refined wavefront sets with a parameter bijection
     (`A i ∩ Γ = B (e i) ∩ Γ`) transfers through `closure (⋃ i, ·)` to equality on `Γ`.
2. **Hypoellipticity, noncharacteristic cone regularity, and residual wavefront sets
   (`namespace Distribution`)**:
   - `Distribution.singularSupport_subset_iff_forall_isOpen_isSmoothNear` and
     `Distribution.singularSupport_eq_iff_forall_isOpen_isSmoothNear`: equivalence between
     singular-support preservation and open-set smoothness propagation.
   - `Distribution.singularSupport_eq_of_waveFrontSet_eq`: wavefront equality implies
     singular-support equality via Hörmander's wavefront projection theorem.
   - `Distribution.waveFrontSet_constDiffOp_inter_eq_of_principalSymbol_ne_zero`: nonvanishing of
     the classical principal symbol on `Γ` yields microlocal hypoellipticity on `Γ`.
   - `Distribution.residualWaveFrontSet S T`: the subspace-residual wavefront set
     `{p ∈ Ω × (E \ {0}) | ∀ W ∈ S, p ∈ (T - W).waveFrontSet}`, proved to be a closed cone in
     `Ω × (E \ {0})` contained in `T.waveFrontSet` (when `0 ∈ S`), antitone in `S`, empty on `S`,
     and functorial under microlocal linear operators.

## Main declarations

* `TauCeti.CotangentBundle.punctured`, `TauCeti.CotangentBundle.IsCone`,
  `TauCeti.CotangentBundle.isCone_empty`, `TauCeti.CotangentBundle.isCone_punctured`,
  `TauCeti.CotangentBundle.IsCone.inter`, `TauCeti.CotangentBundle.IsCone.union`,
  `TauCeti.CotangentBundle.IsCone.iUnion`.
* `TauCeti.CotangentBundle.closure_inter_open_eq`,
  `TauCeti.CotangentBundle.closure_iUnion_inter_open_eq_of_equiv`,
  `TauCeti.CotangentBundle.closure_iUnion_eq_of_equiv`.
* `Distribution.singularSupport_subset_iff_forall_isOpen_isSmoothNear`,
  `Distribution.singularSupport_eq_iff_forall_isOpen_isSmoothNear`,
  `Distribution.singularSupport_eq_of_waveFrontSet_eq`,
  `Distribution.waveFrontSet_constDiffOp_inter_eq_of_principalSymbol_ne_zero`.
* `Distribution.residualWaveFrontSet`,
  `Distribution.residualWaveFrontSet_subset_waveFrontSet_of_zero_mem`,
  `Distribution.smul_mem_residualWaveFrontSet_iff`,
  `Distribution.isOpen_diff_residualWaveFrontSet`, `Distribution.residualWaveFrontSet_anti`,
  `Distribution.residualWaveFrontSet_eq_empty_of_mem`,
  `Distribution.residualWaveFrontSet_map_subset`.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Distributions Topology RealInnerProductSpace ContDiff

/-! ### 1. Punctured cotangent bundles, cotangent cones, and open-cone closure transfer -/

namespace TauCeti.CotangentBundle

section Cones

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The punctured cotangent bundle $T^*M \setminus 0 = \{p \in T^*M \mid p_2 \neq 0\}$. -/
def punctured (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Set (CotangentBundle I M) :=
  {p : CotangentBundle I M | p.2 ≠ 0}

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

@[simp, grind =]
theorem mem_punctured_iff {p : CotangentBundle I M} :
    p ∈ punctured I M ↔ p.2 ≠ 0 := by rfl

/-- Fiberwise scalar multiplication $(x, \xi) \mapsto (x, t \xi)$ on `CotangentBundle I M`. -/
def fiberSmul (t : ℝ) (p : CotangentBundle I M) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) p.proj (t • p.2)

@[simp]
theorem fiberSmul_proj (t : ℝ) (p : CotangentBundle I M) :
    (fiberSmul t p).proj = p.proj := by rfl

@[simp]
theorem fiberSmul_snd (t : ℝ) (p : CotangentBundle I M) :
    (fiberSmul t p).2 = t • p.2 := by rfl

@[simp]
theorem fiberSmul_one (p : CotangentBundle I M) :
    fiberSmul 1 p = p :=
  CotangentBundle.ext rfl fun v ↦ one_smul ℝ (p.2 v)

theorem fiberSmul_fiberSmul (s t : ℝ) (p : CotangentBundle I M) :
    fiberSmul s (fiberSmul t p) = fiberSmul (s * t) p :=
  CotangentBundle.ext rfl fun v ↦ (mul_smul s t (p.2 v)).symm

/-- A subset `Γ ⊆ CotangentBundle I M` is a **cotangent cone** if it lies in `punctured I M` and is
invariant under `fiberSmul t` for every `t > 0`. -/
def IsCone (Γ : Set (CotangentBundle I M)) : Prop :=
  Γ ⊆ punctured I M ∧ ∀ ⦃p : CotangentBundle I M⦄, p ∈ Γ → ∀ t : ℝ, 0 < t → fiberSmul t p ∈ Γ

@[simp]
theorem isCone_iff {Γ : Set (CotangentBundle I M)} :
    IsCone Γ ↔
      Γ ⊆ punctured I M ∧
        ∀ ⦃p : CotangentBundle I M⦄, p ∈ Γ → ∀ t : ℝ, 0 < t → fiberSmul t p ∈ Γ := by rfl

/-- The empty subset of `CotangentBundle I M` is a cotangent cone. -/
theorem isCone_empty : IsCone (∅ : Set (CotangentBundle I M)) :=
  ⟨empty_subset _, fun _ hp _ _ ↦ hp.elim⟩

/-- The full punctured cotangent bundle `punctured I M` is a cotangent cone. -/
theorem isCone_punctured : IsCone (punctured I M) :=
  ⟨Subset.rfl, fun _ hp _ ht ↦ smul_ne_zero ht.ne' hp⟩

/-- Intersection of two cotangent cones is a cotangent cone. -/
theorem IsCone.inter {Γ₁ Γ₂ : Set (CotangentBundle I M)}
    (h₁ : IsCone Γ₁) (h₂ : IsCone Γ₂) : IsCone (Γ₁ ∩ Γ₂) :=
  ⟨inter_subset_left.trans h₁.1, fun _ hp t ht ↦ ⟨h₁.2 hp.1 t ht, h₂.2 hp.2 t ht⟩⟩

/-- Union of two cotangent cones is a cotangent cone. -/
theorem IsCone.union {Γ₁ Γ₂ : Set (CotangentBundle I M)}
    (h₁ : IsCone Γ₁) (h₂ : IsCone Γ₂) : IsCone (Γ₁ ∪ Γ₂) :=
  ⟨union_subset h₁.1 h₂.1, fun _ hp t ht ↦ hp.elim (fun h ↦ Or.inl (h₁.2 h t ht))
    (fun h ↦ Or.inr (h₂.2 h t ht))⟩

/-- Arbitrary indexed union of cotangent cones is a cotangent cone. -/
theorem IsCone.iUnion {ι : Type*} {Γ : ι → Set (CotangentBundle I M)} (h : ∀ i, IsCone (Γ i)) :
    IsCone (⋃ i, Γ i) :=
  ⟨iUnion_subset fun i ↦ (h i).1, fun _ hp t ht ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨i, (h i).2 hi t ht⟩⟩

end Cones

section OpenConeClosureTransfer

/-- In any topological space, intersecting `closure S` with an open set `Γ` agrees with
`closure (S ∩ Γ) ∩ Γ`. -/
theorem closure_inter_open_eq {X : Type*} [TopologicalSpace X] (S : Set X) {Γ : Set X}
    (hΓ : IsOpen Γ) : closure S ∩ Γ = closure (S ∩ Γ) ∩ Γ := by
  refine Subset.antisymm (fun x ⟨hxcl, hxΓ⟩ ↦ ⟨?_, hxΓ⟩)
    (inter_subset_inter_left Γ (closure_mono inter_subset_left))
  rw [mem_closure_iff] at hxcl ⊢
  intro U hU hxU
  obtain ⟨y, ⟨hyU, hyΓ⟩, hyS⟩ := hxcl (U ∩ Γ) (hU.inter hΓ) ⟨hxU, hxΓ⟩
  exact ⟨y, hyU, hyS, hyΓ⟩

/-- **Open-cone closure transfer.** Let `Γ` be an open set in a topological space `X`, let
`A, B : ι → Set X` be indexed families, and let `e : ι ≃ ι` be a bijection such that
`A i ∩ Γ = B (e i) ∩ Γ` for every `i`. Then `closure (⋃ i, A i) ∩ Γ = closure (⋃ i, B i) ∩ Γ`. -/
theorem closure_iUnion_inter_open_eq_of_equiv {X ι : Type*} [TopologicalSpace X]
    (A B : ι → Set X) {Γ : Set X} (hΓ : IsOpen Γ) (e : ι ≃ ι)
    (hAB : ∀ i, A i ∩ Γ = B (e i) ∩ Γ) :
    closure (⋃ i, A i) ∩ Γ = closure (⋃ i, B i) ∩ Γ := by
  have hiUnion : (⋃ i, A i) ∩ Γ = (⋃ i, B i) ∩ Γ := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    refine ⟨fun ⟨⟨i, hi⟩, hxΓ⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hxΓ⟩ ↦ ?_⟩
    · have hmem : x ∈ B (e i) ∩ Γ := hAB i ▸ ⟨hi, hxΓ⟩
      exact ⟨⟨e i, hmem.1⟩, hmem.2⟩
    · have hmem : x ∈ A (e.symm j) ∩ Γ := by
        rw [hAB (e.symm j), e.apply_symm_apply]
        exact ⟨hj, hxΓ⟩
      exact ⟨⟨e.symm j, hmem.1⟩, hmem.2⟩
  rw [closure_inter_open_eq _ hΓ, hiUnion, ← closure_inter_open_eq _ hΓ]

/-- Global closure transfer when `A i = B (e i)` for a bijection `e : ι ≃ ι`. -/
theorem closure_iUnion_eq_of_equiv {X ι : Type*} [TopologicalSpace X]
    (A B : ι → Set X) (e : ι ≃ ι) (hAB : ∀ i, A i = B (e i)) :
    closure (⋃ i, A i) = closure (⋃ i, B i) := by
  simpa using closure_iUnion_inter_open_eq_of_equiv A B isOpen_univ e
    (fun i ↦ by simp [hAB i])

end OpenConeClosureTransfer

end TauCeti.CotangentBundle

/-! ### 2. Hypoellipticity, cone regularity, and residual wavefront calculus -/

namespace Distribution

section HypoellipticityAndConeRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

section Measurable

variable [MeasurableSpace E] [BorelSpace E]

/-- **Open-set characterization of singular-support inclusion.** For `T, S : 𝓓'(Ω, ℂ)`,
`T.singularSupport ⊆ S.singularSupport` holds if and only if on every open set `U ⊆ Ω` where `S`
is locally smooth near every point, `T` is also locally smooth near every point. -/
theorem singularSupport_subset_iff_forall_isOpen_isSmoothNear {T S : 𝓓'(Ω, ℂ)} :
    T.singularSupport ⊆ S.singularSupport ↔
      ∀ U : Set E, IsOpen U → U ⊆ Ω →
        (∀ x ∈ U, S.IsSmoothNear x) → ∀ x ∈ U, T.IsSmoothNear x := by
  refine ⟨fun hsub U _ hUΩ hS x hxU ↦ ?_, fun h x hxT ↦ ?_⟩
  · by_contra hnot
    exact (mem_singularSupport_iff_not_isSmoothNear.1
      (hsub (mem_singularSupport_iff_not_isSmoothNear.2 ⟨hUΩ hxU, hnot⟩))).2 (hS x hxU)
  · obtain ⟨hxTΩ, hxTns⟩ := mem_singularSupport_iff_not_isSmoothNear.1 hxT
    refine mem_singularSupport_iff_not_isSmoothNear.2 ⟨hxTΩ, fun hSx ↦ hxTns ?_⟩
    let U : Set E := (Ω : Set E) \ S.singularSupport
    have hUopen : IsOpen U := S.isOpen_diff_singularSupport
    have hUΩ : U ⊆ Ω := sdiff_subset
    have hS_on_U : ∀ y ∈ U, S.IsSmoothNear y := fun y hy ↦ by
      by_contra hny
      exact hy.2 (mem_singularSupport_iff_not_isSmoothNear.2 ⟨hy.1, hny⟩)
    exact h U hUopen hUΩ hS_on_U x
      ⟨hxTΩ, fun hc ↦ (mem_singularSupport_iff_not_isSmoothNear.1 hc).2 hSx⟩

/-- **Open-set characterization of hypoellipticity for pseudolocal operators.** If `P` satisfies
`(P T).singularSupport ⊆ T.singularSupport` for every `T : 𝓓'(Ω, ℂ)`, then
`∀ T, (P T).singularSupport = T.singularSupport` iff `P` reflects local smoothness on every open
subset `U ⊆ Ω`. -/
theorem singularSupport_eq_iff_forall_isOpen_isSmoothNear (P : 𝓓'(Ω, ℂ) → 𝓓'(Ω, ℂ))
    (hpseudo : ∀ T : 𝓓'(Ω, ℂ), (P T).singularSupport ⊆ T.singularSupport) :
    (∀ T : 𝓓'(Ω, ℂ), (P T).singularSupport = T.singularSupport) ↔
      ∀ (T : 𝓓'(Ω, ℂ)) (U : Set E), IsOpen U → U ⊆ Ω →
        (∀ x ∈ U, (P T).IsSmoothNear x) → ∀ x ∈ U, T.IsSmoothNear x := by
  refine ⟨fun heq T ↦ singularSupport_subset_iff_forall_isOpen_isSmoothNear.mp (heq T).ge,
    fun h T ↦ (hpseudo T).antisymm
      (singularSupport_subset_iff_forall_isOpen_isSmoothNear.mpr (h T))⟩

/-- **Wavefront equality implies singular-support equality.** By Hörmander's wavefront projection
theorem `Prod.fst '' T.waveFrontSet = T.singularSupport`, microlocal hypoellipticity on the full
punctured phase space implies hypoellipticity. -/
theorem singularSupport_eq_of_waveFrontSet_eq {T S : 𝓓'(Ω, ℂ)}
    (h : S.waveFrontSet = T.waveFrontSet) :
    S.singularSupport = T.singularSupport := by
  rw [← S.fst_image_waveFrontSet, ← T.fst_image_waveFrontSet, h]

end Measurable

/-- **Microlocal hypoellipticity on noncharacteristic cones.** If the formal-order-`m` principal
symbol of `constDiffOp s v c` vanishes nowhere on `Γ ⊆ E × E`, then
`(constDiffOp s v c T).waveFrontSet ∩ Γ = T.waveFrontSet ∩ Γ` for every `T : 𝓓'(Ω, ℂ)`. -/
theorem waveFrontSet_constDiffOp_inter_eq_of_principalSymbol_ne_zero {ι : Type*} {k : ι → ℕ}
    {m : ℕ} {s : Finset ι} {v : ∀ i, Fin (k i) → E} {c : ι → ℂ} (hm : ∀ i ∈ s, k i ≤ m)
    {Γ : Set (E × E)} (hnonvanish : ∀ p ∈ Γ, constDiffPrincipalSymbol m s v c p.2 ≠ 0)
    (T : 𝓓'(Ω, ℂ)) :
    (constDiffOp s v c T).waveFrontSet ∩ Γ = T.waveFrontSet ∩ Γ := by
  refine Subset.antisymm
    (inter_subset_inter_left Γ (waveFrontSet_constDiffOp_subset s v c T)) ?_
  rintro p ⟨hpT, hpΓ⟩
  rcases waveFrontSet_subset_constDiffOp_union_charSet (v := v) (c := c) hm T hpT with hpP | hpC
  · exact ⟨hpP, hpΓ⟩
  · exact absurd hpC.2.2 (hnonvanish p hpΓ)

end HypoellipticityAndConeRegularity

section ResidualWaveFrontSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- The **residual wavefront set** of `T : 𝓓'(Ω, ℂ)` modulo a regularity class `S ⊆ 𝓓'(Ω, ℂ)`:
`p = (x, ξ) ∈ Ω × (E \ {0})` belongs to `residualWaveFrontSet S T` iff no `W ∈ S` cancels the
microlocal singularity of `T` at `p` (`∀ W ∈ S, p ∈ (T - W).waveFrontSet`). -/
def residualWaveFrontSet (S : Set 𝓓'(Ω, ℂ)) (T : 𝓓'(Ω, ℂ)) : Set (E × E) :=
  {p ∈ (Ω : Set E) ×ˢ ({0}ᶜ : Set E) | ∀ W ∈ S, p ∈ (T - W).waveFrontSet}

@[simp, grind =]
theorem mem_residualWaveFrontSet_iff {S : Set 𝓓'(Ω, ℂ)} {T : 𝓓'(Ω, ℂ)} {p : E × E} :
    p ∈ residualWaveFrontSet S T ↔
      p ∈ (Ω : Set E) ×ˢ ({0}ᶜ : Set E) ∧ ∀ W ∈ S, p ∈ (T - W).waveFrontSet := by rfl

/-- `residualWaveFrontSet S T` lies in `Ω × (E \ {0})`. -/
theorem residualWaveFrontSet_subset (S : Set 𝓓'(Ω, ℂ)) (T : 𝓓'(Ω, ℂ)) :
    residualWaveFrontSet S T ⊆ (Ω : Set E) ×ˢ ({0}ᶜ : Set E) :=
  fun _ hp ↦ hp.1

/-- Whenever `0 ∈ S`, `residualWaveFrontSet S T ⊆ T.waveFrontSet`. -/
theorem residualWaveFrontSet_subset_waveFrontSet_of_zero_mem {S : Set 𝓓'(Ω, ℂ)}
    (h0 : (0 : 𝓓'(Ω, ℂ)) ∈ S) (T : 𝓓'(Ω, ℂ)) :
    residualWaveFrontSet S T ⊆ T.waveFrontSet := by
  intro p hp
  simpa using hp.2 0 h0

/-- `residualWaveFrontSet S T` is conic in the frequency variable under positive real scaling. -/
theorem smul_mem_residualWaveFrontSet_iff {S : Set 𝓓'(Ω, ℂ)} {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    {t : ℝ} (ht : 0 < t) :
    (x, t • ξ) ∈ residualWaveFrontSet S T ↔ (x, ξ) ∈ residualWaveFrontSet S T := by
  simp only [mem_residualWaveFrontSet_iff, mem_prod, mem_compl_iff, mem_singleton_iff,
    smul_eq_zero, ht.ne', false_or, smul_mem_waveFrontSet_iff ht]

/-- `residualWaveFrontSet S T` is relatively closed in `Ω × (E \ {0})` (its complement in
`Ω × (E \ {0})` is open in `E × E`). -/
theorem isOpen_diff_residualWaveFrontSet (S : Set 𝓓'(Ω, ℂ)) (T : 𝓓'(Ω, ℂ)) :
    IsOpen (((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) \ residualWaveFrontSet S T) := by
  have heq : ((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) \ residualWaveFrontSet S T =
      ⋃ W ∈ S, (((Ω : Set E) ×ˢ ({0}ᶜ : Set E)) \ (T - W).waveFrontSet) := by
    ext p
    simp only [Set.mem_sdiff, mem_residualWaveFrontSet_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hp, hnot⟩
      have hex : ∃ W ∈ S, p ∉ (T - W).waveFrontSet := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hp, hall⟩
      obtain ⟨W, hWS, hpW⟩ := hex
      exact ⟨W, hWS, hp, hpW⟩
    · rintro ⟨W, hWS, hp, hpW⟩
      exact ⟨hp, fun h ↦ hpW (h.2 W hWS)⟩
  rw [heq]
  exact isOpen_biUnion fun W _ ↦ (T - W).isOpen_diff_waveFrontSet

/-- Antitonicity in the regularity class: enlarging `S₁ ⊆ S₂` shrinks `residualWaveFrontSet`. -/
theorem residualWaveFrontSet_anti {S₁ S₂ : Set 𝓓'(Ω, ℂ)} (hS : S₁ ⊆ S₂) (T : 𝓓'(Ω, ℂ)) :
    residualWaveFrontSet S₂ T ⊆ residualWaveFrontSet S₁ T :=
  fun _ ⟨hp, hW⟩ ↦ ⟨hp, fun W hW₁ ↦ hW W (hS hW₁)⟩

/-- If `T ∈ S`, then `residualWaveFrontSet S T = ∅`. -/
theorem residualWaveFrontSet_eq_empty_of_mem [FiniteDimensional ℝ E] {S : Set 𝓓'(Ω, ℂ)}
    {T : 𝓓'(Ω, ℂ)} (hT : T ∈ S) :
    residualWaveFrontSet S T = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hmem := hp.2 T hT
  rw [sub_self, waveFrontSet_zero] at hmem
  exact hmem

/-- **Microlocal mapping theorem for residual wavefront sets.** If a linear operator
`P : 𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ)` is microlocal (`∀ U, (P U).waveFrontSet ⊆ U.waveFrontSet`) and maps
`S₁` into `S₂`, then `residualWaveFrontSet S₂ (P T) ⊆ residualWaveFrontSet S₁ T` for all `T`. -/
theorem residualWaveFrontSet_map_subset {S₁ S₂ : Set 𝓓'(Ω, ℂ)}
    (P : 𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ))
    (hmic : ∀ U : 𝓓'(Ω, ℂ), (P U).waveFrontSet ⊆ U.waveFrontSet)
    (hmaps : MapsTo P S₁ S₂) (T : 𝓓'(Ω, ℂ)) :
    residualWaveFrontSet S₂ (P T) ⊆ residualWaveFrontSet S₁ T := by
  intro p ⟨hp, hPT⟩
  refine ⟨hp, fun W hW₁ ↦ ?_⟩
  have hPW := hPT (P W) (hmaps hW₁)
  rw [← map_sub] at hPW
  exact hmic (T - W) hPW

end ResidualWaveFrontSet

end Distribution
