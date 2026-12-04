module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville

/-!
# Semi-Eulerian Simplicial Complexes and Dehn–Sommerville Reciprocity

Semi-Eulerian simplicial precomplexes and abstract simplicial complexes of dimension $d$, comparison
with Eulerian sphere complexes, the coface generating-polynomial identity, Grünbaum–Macdonald
relative polynomial reciprocity in the presence of a boundary subcomplex, Klee's combinatorial
Poincaré Euler vanishing in odd dimension, Novik–Swartz $h$-polynomial and $h$-vector reciprocity,
the codimension-one ridge identity $2 f_{d - 1}(K) = (d + 1) f_d(K)$, and concrete separation
witnesses, formalized under standard Lean axioms.

## Main definitions

- `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian`: semi-Eulerian predicate for simplicial
  precomplexes of dimension `d` (finite faces, pure of dimension `d`, and
  `χ(\mathrm{lk}_K(σ)) = 1 - (-1)^{d + n}` for every `n`-face `σ`).
- `PaperLib.AbstractSimplicialComplex.IsSemiEulerian`: semi-Eulerian predicate for abstract
  simplicial complexes of dimension `d` via the underlying precomplex.
- `PaperLib.PreAbstractSimplicialComplex.disjointTwoSpheres`: vertex-disjoint union of two
  tetrahedral `2`-spheres on `Fin 4 ⊕ Fin 4`.

## Main results

- `PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_def`,
  `PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_iff`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.finite_faces`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.isPure`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.eulerChar_link`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.card_le`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.dimension_eq`,
  `PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_iff_one_sub_eulerChar_link`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.one_sub_eulerChar_link`,
  `PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_bot`,
  `PaperLib.PreAbstractSimplicialComplex.IsEulerianSphere.isSemiEulerian_of_isPure`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.isEulerianSphere_iff`,
  `PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_simplexBoundary`,
  `PaperLib.PreAbstractSimplicialComplex.eulerChar_map_of_injective`,
  `PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_map_iff`,
  `PaperLib.AbstractSimplicialComplex.isSemiEulerian_def`,
  `PaperLib.AbstractSimplicialComplex.isSemiEulerian_iff`,
  `PaperLib.AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isSemiEulerian`:
  foundational characterizations, relabeling invariance, and comparison with Eulerian spheres.
- `PaperLib.PreAbstractSimplicialComplex.sum_faceCount_neg_one_sub_X_pow`,
  `PaperLib.PreAbstractSimplicialComplex.sum_faceCount_neg_one_sub_X_pow_of_boundary_links`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.sum_faceCount_neg_one_sub_X_pow`:
  coface generating-polynomial identity and Grünbaum–Macdonald boundary polynomial reciprocity.
- `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.eulerChar_eq_zero_of_odd`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.hNumber_sub_eq`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.two_mul_faceCount_pred_eq`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian`
  (`sum_augFaceCount_X_sub_one_pow_sub_hPolynomial`):
  Klee's odd-dimensional Euler vanishing, Novik–Swartz `h`-polynomial and `h`-vector reciprocity,
  and the codimension-one ridge identity.
- `PaperLib.PreAbstractSimplicialComplex.eulerChar_map_inl_sup_map_inr`,
  `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian.map_inl_sup_map_inr`,
  `PaperLib.PreAbstractSimplicialComplex.disjointTwoSpheres_def`,
  `PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_disjointTwoSpheres`,
  `PaperLib.PreAbstractSimplicialComplex.eulerChar_disjointTwoSpheres`,
  `PaperLib.PreAbstractSimplicialComplex.not_isEulerianSphere_disjointTwoSpheres`,
  `PaperLib.PreAbstractSimplicialComplex.not_isSemiEulerian_twoEdgePath`:
  disjoint-union stability and concrete separation witnesses.

## References

- V. Klee, *A Combinatorial Analogue of Poincaré's Duality Theorem*, Canadian Journal of
  Mathematics (1964), DOI: `10.4153/cjm-1964-053-0`.
- M. M. Bayer and L. J. Billera, *Generalized Dehn-Sommerville relations for polytopes, spheres and
  Eulerian partially ordered sets*, Inventiones Mathematicae (1985), DOI: `10.1007/bf01388660`.
- B. Grünbaum, *Convex Polytopes*, Springer-Verlag (2003), DOI: `10.1007/978-1-4613-0019-9`.
- I. Novik and E. Swartz, *Applications of Klee's Dehn–Sommerville Relations*, Discrete &
  Computational Geometry (2009), DOI: `10.1007/s00454-009-9187-x`.

## Tags

simplicial complex, semi-Eulerian complex, Dehn-Sommerville relations, h-vector,
Euler characteristic
-/

public section

/-! ### 1. Semi-Eulerian simplicial complexes and comparison with Eulerian spheres -/

section

open PreAbstractSimplicialComplex

namespace PaperLib.PreAbstractSimplicialComplex

section Definitions

variable {ι : Type*} [DecidableEq ι]

private lemma mem_faces_iff {α : Type*} {K : PreAbstractSimplicialComplex α} {σ : Finset α} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

private lemma neg_one_pow_add_eq_sub {d n : ℕ} (hnd : n ≤ d) :
    (-1 : ℤ) ^ (d + n) = (-1 : ℤ) ^ (d - n) := by
  rw [show d + n = (d - n) + 2 * n by omega, pow_add, pow_mul]
  norm_num

/-- `K` is a semi-Eulerian simplicial precomplex of dimension `d` if `K` has finitely many faces,
is pure of dimension `d`, and satisfies `χ(\mathrm{lk}_K(σ)) = 1 - (-1)^{d + n}` for every
`n`-dimensional face `σ ∈ K` (`|σ| = n + 1`). -/
def IsSemiEulerian (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.faces.Finite ∧ K.IsPure d ∧
    ∀ (n : ℕ) ⦃σ : Finset ι⦄, σ ∈ K → σ.card = n + 1 →
      (link K σ).eulerChar = 1 - (-1 : ℤ) ^ (d + n)

/-- Definitional characterization of `PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian`. -/
theorem isSemiEulerian_def (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    IsSemiEulerian K d ↔
      K.faces.Finite ∧ K.IsPure d ∧
        ∀ (n : ℕ) ⦃σ : Finset ι⦄, σ ∈ K → σ.card = n + 1 →
          (link K σ).eulerChar = 1 - (-1 : ℤ) ^ (d + n) := by rfl

/-- Explicit characterization of `IsSemiEulerian K d` via face finiteness, purity of dimension `d`,
and link Euler characteristics `χ(\mathrm{lk}_K(σ)) = 1 - (-1)^{d + n}`. -/
@[grind =]
theorem isSemiEulerian_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    IsSemiEulerian K d ↔
      K.faces.Finite ∧ K.IsPure d ∧
        ∀ (n : ℕ), ∀ σ ∈ K, σ.card = n + 1 →
          (link K σ).eulerChar = 1 - (-1 : ℤ) ^ (d + n) := by
  rw [isSemiEulerian_def]

/-- Every semi-Eulerian precomplex has finitely many faces. -/
theorem IsSemiEulerian.finite_faces {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : IsSemiEulerian K d) : K.faces.Finite := h.1

/-- Every semi-Eulerian precomplex of dimension `d` is pure of dimension `d`. -/
theorem IsSemiEulerian.isPure {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : IsSemiEulerian K d) : K.IsPure d := h.2.1

/-- In a semi-Eulerian precomplex of dimension `d`, every `n`-dimensional face `σ` (`|σ| = n + 1`)
has link Euler characteristic `1 - (-1)^{d + n}`. -/
theorem IsSemiEulerian.eulerChar_link {K : PreAbstractSimplicialComplex ι} {d n : ℕ}
    {σ : Finset ι} (h : IsSemiEulerian K d) (hσ : σ ∈ K) (hc : σ.card = n + 1) :
    (link K σ).eulerChar = 1 - (-1 : ℤ) ^ (d + n) := h.2.2 n hσ hc

/-- Every face of a semi-Eulerian precomplex of dimension `d` has cardinality at most `d + 1`. -/
theorem IsSemiEulerian.card_le {K : PreAbstractSimplicialComplex ι} {d : ℕ} {σ : Finset ι}
    (h : IsSemiEulerian K d) (hσ : σ ∈ K) : σ.card ≤ d + 1 := h.isPure.card_le hσ

/-- Every nonvoid semi-Eulerian precomplex of dimension `d` has dimension `d`. -/
theorem IsSemiEulerian.dimension_eq {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : IsSemiEulerian K d) (hK : K ≠ ⊥) : K.dimension = (d : WithBot ℕ∞) :=
  h.isPure.dimension_eq hK

/-- Equivalent cardinality-indexed characterization of `IsSemiEulerian K d` via
`1 - χ(\mathrm{lk}_K(σ)) = (-1)^{d + 1 - |σ|}` for every face `σ ∈ K`. -/
theorem isSemiEulerian_iff_one_sub_eulerChar_link {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    IsSemiEulerian K d ↔
      K.faces.Finite ∧ K.IsPure d ∧
        ∀ σ ∈ K, 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d + 1 - σ.card) := by
  rw [isSemiEulerian_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hpure ↦
    ⟨fun hlk σ hσ ↦ ?_, fun hlk n σ hσ hc ↦ ?_⟩
  · have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
    have hle : σ.card ≤ d + 1 := hpure.card_le hσ
    have hc : σ.card = (σ.card - 1) + 1 := by omega
    have hchi := hlk (σ.card - 1) σ hσ hc
    rw [show d + 1 - σ.card = d - (σ.card - 1) by omega, ← neg_one_pow_add_eq_sub (by omega)]
    linarith
  · have hle : n ≤ d := by have := hpure.card_le hσ; omega
    have hchi := hlk σ hσ
    rw [hc, show d + 1 - (n + 1) = d - n by omega, ← neg_one_pow_add_eq_sub hle] at hchi
    linarith

/-- In a semi-Eulerian precomplex of dimension `d`, every face `σ ∈ K` satisfies
`1 - χ(\mathrm{lk}_K(σ)) = (-1)^{d + 1 - |σ|}`. -/
theorem IsSemiEulerian.one_sub_eulerChar_link {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {σ : Finset ι} (h : IsSemiEulerian K d) (hσ : σ ∈ K) :
    1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d + 1 - σ.card) :=
  (isSemiEulerian_iff_one_sub_eulerChar_link.mp h).2.2 σ hσ

/-- The void precomplex `⊥` is semi-Eulerian of every dimension `d`. -/
@[simp]
theorem isSemiEulerian_bot (d : ℕ) : IsSemiEulerian (⊥ : PreAbstractSimplicialComplex ι) d :=
  ⟨Set.finite_empty, isPure_iff.mpr fun _ hσ ↦ hσ.elim, fun _ _ hσ ↦ hσ.elim⟩

/-- Every pure Eulerian sphere complex of rank `d + 1` (pure of dimension `d`) is semi-Eulerian of
dimension `d`. -/
theorem IsEulerianSphere.isSemiEulerian_of_isPure {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : K.IsEulerianSphere (d + 1)) (hpure : K.IsPure d) : IsSemiEulerian K d := by
  obtain ⟨hfin, _, _, hlk⟩ := isEulerianSphere_iff.mp h
  exact isSemiEulerian_iff_one_sub_eulerChar_link.mpr ⟨hfin, hpure, hlk⟩

/-- A semi-Eulerian precomplex `K` of dimension `d` is an Eulerian sphere complex of rank `d + 1`
if and only if `χ(K) = 1 + (-1)^d`. -/
theorem IsSemiEulerian.isEulerianSphere_iff {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : IsSemiEulerian K d) :
    K.IsEulerianSphere (d + 1) ↔ K.eulerChar = 1 + (-1 : ℤ) ^ d := by
  rw [PreAbstractSimplicialComplex.isEulerianSphere_iff]
  refine ⟨fun ⟨_, _, hchi, _⟩ ↦ by rw [pow_succ] at hchi; linarith, fun hchi ↦
    ⟨h.finite_faces, fun _ hσ ↦ h.card_le hσ, by rw [hchi, pow_succ]; ring,
      fun _ hσ ↦ h.one_sub_eulerChar_link hσ⟩⟩

/-- For `V.card = d + 2`, the simplex boundary `simplexBoundary V` is semi-Eulerian of
dimension `d`. -/
theorem isSemiEulerian_simplexBoundary {V : Finset ι} {d : ℕ} (hV : V.card = d + 2) :
    IsSemiEulerian (simplexBoundary V) d :=
  IsEulerianSphere.isSemiEulerian_of_isPure
    (isEulerianSphere_simplexBoundary (d := d + 1) hV) (isPure_simplexBoundary hV)

private lemma link_map_image {κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {τ : Finset ι} {f : ι → κ} (hf : Function.Injective f) :
    (link K τ).map f = link (K.map f) (τ.image f) :=
  SetLike.ext fun ω ↦ by
    rw [mem_map_iff, mem_link_nonempty]
    refine ⟨fun ⟨ρ, hρ, h⟩ ↦ ?_, fun ⟨hne, hdis, hωτ⟩ ↦ ?_⟩
    · subst h
      obtain ⟨hne, hdis, hρτ⟩ := mem_link_nonempty.mp hρ
      exact ⟨hne.image f, Finset.disjoint_left.mpr fun _ hx hy ↦
        let ⟨_, hxρ, e1⟩ := Finset.mem_image.mp hx
        let ⟨_, hyτ, e2⟩ := Finset.mem_image.mp hy
        Finset.disjoint_left.mp hdis hxρ (hf (e1.trans e2.symm) ▸ hyτ),
        by rw [← Finset.image_union]; exact mem_map_iff.mpr ⟨ρ ∪ τ, hρτ, rfl⟩⟩
    · obtain ⟨η, hηK, hη⟩ := mem_map_iff.mp hωτ
      obtain ⟨ρ, -, rfl⟩ :=
        Finset.subset_image_iff.mp (hη ▸ Finset.subset_union_left : ω ⊆ η.image f)
      have hη_eq : ρ ∪ τ = η := (Finset.image_inj hf).mp (by rw [Finset.image_union, hη])
      exact ⟨ρ, mem_link_nonempty.mpr ⟨Finset.image_nonempty.mp hne,
        Finset.disjoint_left.mpr fun _ hxρ hxτ ↦
          Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem f hxρ)
            (Finset.mem_image_of_mem f hxτ),
        hη_eq.symm ▸ hηK⟩, rfl⟩

/-- An injective vertex relabeling preserves the combinatorial Euler characteristic. -/
theorem eulerChar_map_of_injective {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {f : α → β} (hf : Function.Injective f) :
    (K.map f).eulerChar = K.eulerChar := by
  classical
  let e : TauCeti.SetLike.Face K ≃ TauCeti.SetLike.Face (K.map f) :=
    { toFun := fun σ ↦ ⟨σ.1.image f, mem_map_iff.mpr ⟨σ.1, σ.2, rfl⟩⟩
      invFun := fun τ ↦
        ⟨τ.1.preimage f hf.injOn, by
          obtain ⟨σ, hσ, hστ⟩ := mem_map_iff.mp τ.2
          have hpre : τ.1.preimage f hf.injOn = σ := by
            rw [← hστ]; ext x; simp [hf.eq_iff]
          exact hpre ▸ hσ⟩
      left_inv := fun σ ↦ Subtype.ext (by ext x; simp [hf.eq_iff])
      right_inv := fun τ ↦ Subtype.ext (by
        obtain ⟨σ, _, hστ⟩ := mem_map_iff.mp τ.2
        have hpre : τ.1.preimage f hf.injOn = σ := by
          rw [← hστ]; ext x; simp [hf.eq_iff]
        dsimp; rw [hpre, hστ]) }
  rw [eulerChar_def, eulerChar_def, ← finsum_comp_equiv e]
  exact finsum_congr fun σ ↦ by dsimp [e]; rw [Finset.card_image_of_injective σ.1 hf]

/-- An injective vertex relabeling preserves and reflects `IsSemiEulerian`. -/
@[simp]
theorem isSemiEulerian_map_iff {κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} {f : ι → κ} (hf : Function.Injective f) :
    IsSemiEulerian (K.map f) d ↔ IsSemiEulerian K d := by
  rw [isSemiEulerian_iff_one_sub_eulerChar_link, isSemiEulerian_iff_one_sub_eulerChar_link,
    finite_faces_map_iff_of_injective f hf, isPure_map_iff f hf]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h σ hσ ↦ ?_, fun h ω hω ↦ ?_⟩
  · have hc := Finset.card_image_of_injective σ hf
    have hω := h (σ.image f) (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
    rwa [← link_map_image hf, eulerChar_map_of_injective hf, hc] at hω
  · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hω
    rw [← link_map_image hf, eulerChar_map_of_injective hf, Finset.card_image_of_injective σ hf]
    exact h σ hσ

end Definitions

end PaperLib.PreAbstractSimplicialComplex

end

section

open AbstractSimplicialComplex

namespace PaperLib.AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-- An abstract simplicial complex `K` is semi-Eulerian of dimension `d` when its underlying
simplicial precomplex is semi-Eulerian of dimension `d`. -/
def IsSemiEulerian (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian K.toPreAbstractSimplicialComplex d

/-- Definitional bridge from `PaperLib.AbstractSimplicialComplex.IsSemiEulerian` to
`PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian`. -/
theorem isSemiEulerian_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    IsSemiEulerian K d ↔
      PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian K.toPreAbstractSimplicialComplex d := by
  rfl

/-- Explicit characterization of `IsSemiEulerian K d` on an abstract simplicial complex `K`. -/
@[grind =]
theorem isSemiEulerian_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    IsSemiEulerian K d ↔
      K.faces.Finite ∧ K.toPreAbstractSimplicialComplex.IsPure d ∧
        ∀ (n : ℕ), ∀ σ ∈ K, σ.card = n + 1 →
          (K.toPreAbstractSimplicialComplex.link σ).eulerChar = 1 - (-1 : ℤ) ^ (d + n) := by
  rw [isSemiEulerian_def, PaperLib.PreAbstractSimplicialComplex.isSemiEulerian_iff]; rfl

/-- The underlying precomplex of `K` is semi-Eulerian of dimension `d` iff `K` is. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isSemiEulerian (K : AbstractSimplicialComplex ι) (d : ℕ) :
    PaperLib.PreAbstractSimplicialComplex.IsSemiEulerian K.toPreAbstractSimplicialComplex d ↔
      IsSemiEulerian K d := by rfl

end PaperLib.AbstractSimplicialComplex

end

/-! ### 2. Coface and Grünbaum–Macdonald boundary polynomial identities -/

section

open PreAbstractSimplicialComplex

namespace PaperLib.PreAbstractSimplicialComplex

section PolynomialIdentities

variable {ι : Type*} [DecidableEq ι]

private lemma sum_toFinset_pow_eq_sum_faceCount {α : Type*} {K : PreAbstractSimplicialComplex α}
    {d : ℕ} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d + 1) (P : Polynomial ℤ) :
    ∑ σ ∈ hK.toFinset, P ^ σ.card =
      ∑ n ∈ Finset.range (d + 1), Polynomial.C (K.faceCount n : ℤ) * P ^ (n + 1) := by
  classical
  let A : Finset (Finset α) := insert ∅ hK.toFinset
  have hnotMem : (∅ : Finset α) ∉ hK.toFinset := fun h0 ↦
    Finset.not_nonempty_empty (K.isRelLowerSet_faces (hK.mem_toFinset.mp h0)).1
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := fun σ ↦ by
    simp [A, Set.Finite.mem_toFinset, mem_faces_iff]
  have hsum := sum_augFaces_eq_sum_range hA hd (fun i ↦ P ^ i)
  rw [Finset.sum_insert hnotMem, Finset.card_empty, pow_zero, Finset.sum_range_succ',
    augFaceCount_zero, pow_zero, one_smul, add_comm _ (1 : Polynomial ℤ)] at hsum
  refine add_left_cancel (hsum.trans (congrArg ((1 : Polynomial ℤ) + ·) ?_))
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [augFaceCount_succ, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

private lemma neg_one_sub_X_pow_eq_sum_powerset {α : Type*} (τ : Finset α) :
    (-1 - Polynomial.X : Polynomial ℤ) ^ τ.card =
      ∑ σ ∈ τ.powerset,
        Polynomial.C ((-1 : ℤ) ^ σ.card * (-1 : ℤ) ^ (τ.card - σ.card)) *
          Polynomial.X ^ σ.card := by
  classical
  have hprod := Finset.prod_add
    (fun _ ↦ (-Polynomial.X : Polynomial ℤ)) (fun _ ↦ (-1 : Polynomial ℤ)) τ
  simp only [show (-Polynomial.X + (-1) : Polynomial ℤ) = -1 - Polynomial.X by ring,
    Finset.prod_const] at hprod
  refine hprod.trans (Finset.sum_congr rfl fun σ hσ ↦ ?_)
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hσ),
    show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
    mul_pow, ← map_pow, show (-1 : Polynomial ℤ) = Polynomial.C (-1) by simp, ← map_pow,
    mul_right_comm, ← map_mul]

/-- Coface generating-polynomial identity: for `K` finite with face cardinality at most `d + 1`,
`∑_{n = 0}^d f_n(K) (-1 - X)^{n + 1} = -χ(K) + ∑_{σ ∈ K} (-1)^{|σ|} (1 - χ(lk_K(σ))) X^{|σ|}`. -/
theorem sum_faceCount_neg_one_sub_X_pow {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d + 1) :
    ∑ n ∈ Finset.range (d + 1),
        Polynomial.C (K.faceCount n : ℤ) * (-1 - Polynomial.X) ^ (n + 1) =
      Polynomial.C (-K.eulerChar) +
        ∑ σ ∈ hK.toFinset,
          Polynomial.C ((-1 : ℤ) ^ σ.card * (1 - (link K σ).eulerChar)) *
            Polynomial.X ^ σ.card := by
  rw [← sum_toFinset_pow_eq_sum_faceCount hK hd (-1 - Polynomial.X)]
  let f (τ σ : Finset ι) : Polynomial ℤ :=
    Polynomial.C ((-1 : ℤ) ^ σ.card * (-1 : ℤ) ^ (τ.card - σ.card)) * Polynomial.X ^ σ.card
  have hsplit : ∀ τ ∈ hK.toFinset, (-1 - Polynomial.X : Polynomial ℤ) ^ τ.card =
      Polynomial.C ((-1 : ℤ) ^ τ.card) +
        ∑ σ ∈ hK.toFinset, if σ ⊆ τ then f τ σ else 0 := fun τ hτ ↦ by
    have hτK : τ ∈ K := hK.mem_toFinset.mp hτ
    have hempty : (∅ : Finset ι) ∈ τ.powerset := Finset.mem_powerset.mpr (Finset.empty_subset τ)
    have herase : τ.powerset.erase ∅ = hK.toFinset.filter (· ⊆ τ) := by
      ext σ; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
        Set.Finite.mem_toFinset, mem_faces_iff]
      refine ⟨fun ⟨hne, hsub⟩ ↦ ⟨(K.isRelLowerSet_faces hτK).2 hsub
        (Finset.nonempty_iff_ne_empty.mpr hne), hsub⟩,
        fun ⟨hσK, hsub⟩ ↦ ⟨(K.isRelLowerSet_faces hσK).1.ne_empty, hsub⟩⟩
    rw [neg_one_sub_X_pow_eq_sum_powerset τ, ← Finset.add_sum_erase _ _ hempty,
      herase, Finset.sum_filter]
    simp [f]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← map_sum, Finset.sum_comm]
  have hchi : ∑ τ ∈ hK.toFinset, (-1 : ℤ) ^ τ.card = -K.eulerChar := by
    rw [eulerChar_eq_sum_toFinset hK, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [pow_succ]; ring
  rw [hchi]
  refine congrArg (Polynomial.C (-K.eulerChar) + ·) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
  have hσK : σ ∈ K := hK.mem_toFinset.mp hσ
  have hfilt : hK.toFinset.filter (σ ⊆ ·) = (insert ∅ hK.toFinset).filter (σ ⊆ ·) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun h0 ↦
      (K.isRelLowerSet_faces hσK).1.ne_empty (Finset.subset_empty.mp (h0 ▸ h2)), h2⟩⟩
  rw [← Finset.sum_filter]
  have hpull : ∑ τ ∈ hK.toFinset.filter (σ ⊆ ·), f τ σ =
      Polynomial.C ((-1 : ℤ) ^ σ.card *
        ∑ τ ∈ hK.toFinset.filter (σ ⊆ ·), (-1 : ℤ) ^ (τ.card - σ.card)) *
        Polynomial.X ^ σ.card := by
    rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [hpull, hfilt, sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK (Or.inr hσK)]

/-- Grünbaum–Macdonald relative polynomial reciprocity: if faces in a subcomplex `B ≤ K` satisfy
`χ(lk_K(σ)) = 1` and faces in `K \ B` satisfy `1 - χ(lk_K(σ)) = (-1)^{d + 1 - |σ|}`, then
`∑_{n = 0}^d f_n(K) (-1 - X)^{n + 1} = -χ(K) - (-1)^d ∑_{n = 0}^d (f_n(K) - f_n(B)) X^{n + 1}`. -/
theorem sum_faceCount_neg_one_sub_X_pow_of_boundary_links
    {K B : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hBK : B ≤ K) (hB : ∀ σ ∈ B, (link K σ).eulerChar = 1)
    (hint : ∀ σ ∈ K, σ ∉ B → 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d + 1 - σ.card)) :
    ∑ n ∈ Finset.range (d + 1),
        Polynomial.C (K.faceCount n : ℤ) * (-1 - Polynomial.X) ^ (n + 1) =
      Polynomial.C (-K.eulerChar) -
        Polynomial.C ((-1 : ℤ) ^ d) *
          ∑ n ∈ Finset.range (d + 1),
            Polynomial.C ((K.faceCount n : ℤ) - (B.faceCount n : ℤ)) * Polynomial.X ^ (n + 1) := by
  have hBfin : B.faces.Finite := hK.subset hBK
  have hsub : hBfin.toFinset ⊆ hK.toFinset := fun σ hσ ↦
    hK.mem_toFinset.mpr (hBK (hBfin.mem_toFinset.mp hσ))
  have hterm : ∀ σ ∈ hK.toFinset,
      Polynomial.C ((-1 : ℤ) ^ σ.card * (1 - (link K σ).eulerChar)) * Polynomial.X ^ σ.card =
        if σ ∈ hBfin.toFinset then 0
        else Polynomial.C (-((-1 : ℤ) ^ d)) * Polynomial.X ^ σ.card := fun σ hσ ↦ by
    have hσK : σ ∈ K := hK.mem_toFinset.mp hσ
    by_cases hσB : σ ∈ B
    · rw [ite_eq_left (hBfin.mem_toFinset.mpr hσB), hB σ hσB, sub_self, mul_zero, map_zero,
        zero_mul]
    · have hnot : σ ∉ hBfin.toFinset := fun h ↦ hσB (hBfin.mem_toFinset.mp h)
      have hle : σ.card ≤ d + 1 := hd σ hσK
      rw [ite_eq_right hnot, hint σ hσK hσB, ← pow_add, Nat.add_sub_of_le hle, pow_succ]
      simp [mul_neg]
  rw [sum_faceCount_neg_one_sub_X_pow hK hd, Finset.sum_congr rfl hterm]
  have hsdiff : (∑ σ ∈ hK.toFinset,
        if σ ∈ hBfin.toFinset then (0 : Polynomial ℤ)
        else Polynomial.C (-((-1 : ℤ) ^ d)) * Polynomial.X ^ σ.card) =
      -Polynomial.C ((-1 : ℤ) ^ d) *
        ((∑ σ ∈ hK.toFinset, (Polynomial.X : Polynomial ℤ) ^ σ.card) -
          ∑ σ ∈ hBfin.toFinset, (Polynomial.X : Polynomial ℤ) ^ σ.card) := by
    have hpart := Finset.sum_sdiff hsub (f := fun σ ↦
      if σ ∈ hBfin.toFinset then (0 : Polynomial ℤ)
      else Polynomial.C (-((-1 : ℤ) ^ d)) * Polynomial.X ^ σ.card)
    have hzero : ∑ σ ∈ hBfin.toFinset,
        (if σ ∈ hBfin.toFinset then (0 : Polynomial ℤ)
          else Polynomial.C (-((-1 : ℤ) ^ d)) * Polynomial.X ^ σ.card) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ ite_eq_left hσ
    have hleft : ∑ σ ∈ hK.toFinset \ hBfin.toFinset,
        (if σ ∈ hBfin.toFinset then (0 : Polynomial ℤ)
          else Polynomial.C (-((-1 : ℤ) ^ d)) * Polynomial.X ^ σ.card) =
        -Polynomial.C ((-1 : ℤ) ^ d) *
          ∑ σ ∈ hK.toFinset \ hBfin.toFinset, (Polynomial.X : Polynomial ℤ) ^ σ.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ hσ ↦ by
        rw [ite_eq_right (Finset.mem_sdiff.mp hσ).2, map_neg]
    rw [← hpart, hzero, add_zero, hleft,
      eq_sub_of_add_eq
        (Finset.sum_sdiff hsub (f := fun σ ↦ (Polynomial.X : Polynomial ℤ) ^ σ.card))]
  rw [hsdiff, sum_toFinset_pow_eq_sum_faceCount hK hd Polynomial.X,
    sum_toFinset_pow_eq_sum_faceCount hBfin (fun σ hσ ↦ hd σ (hBK hσ)) Polynomial.X,
    ← Finset.sum_sub_distrib]
  have hdiff : (∑ n ∈ Finset.range (d + 1),
        (Polynomial.C (K.faceCount n : ℤ) * Polynomial.X ^ (n + 1) -
          Polynomial.C (B.faceCount n : ℤ) * Polynomial.X ^ (n + 1))) =
      ∑ n ∈ Finset.range (d + 1),
        Polynomial.C ((K.faceCount n : ℤ) - (B.faceCount n : ℤ)) * Polynomial.X ^ (n + 1) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [map_sub, sub_mul]
  rw [hdiff]; ring

/-- Specialization of the coface polynomial identity to a semi-Eulerian complex of dimension `d`:
`∑_{n = 0}^d f_n(K) (-1 - X)^{n + 1} = -χ(K) - (-1)^d ∑_{n = 0}^d f_n(K) X^{n + 1}`. -/
theorem IsSemiEulerian.sum_faceCount_neg_one_sub_X_pow {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} (h : IsSemiEulerian K d) :
    ∑ n ∈ Finset.range (d + 1),
        Polynomial.C (K.faceCount n : ℤ) * (-1 - Polynomial.X) ^ (n + 1) =
      Polynomial.C (-K.eulerChar) -
        Polynomial.C ((-1 : ℤ) ^ d) *
          ∑ n ∈ Finset.range (d + 1),
            Polynomial.C (K.faceCount n : ℤ) * Polynomial.X ^ (n + 1) := by
  have hbm := sum_faceCount_neg_one_sub_X_pow_of_boundary_links h.finite_faces
    (fun _ hσ ↦ h.card_le hσ) (bot_le : (⊥ : PreAbstractSimplicialComplex ι) ≤ K)
    (fun _ hσ ↦ hσ.elim) (fun _ hσ _ ↦ h.one_sub_eulerChar_link hσ)
  simpa [faceCount_bot] using hbm

end PolynomialIdentities

/-! ### 3. Odd-dimensional Euler vanishing and Novik–Swartz Dehn–Sommerville relations -/

section NovikSwartz

variable {ι : Type*} [DecidableEq ι]

/-- Combinatorial Poincaré Euler vanishing: every semi-Eulerian complex of odd dimension `d` has
`χ(K) = 0`. -/
theorem IsSemiEulerian.eulerChar_eq_zero_of_odd {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : IsSemiEulerian K d) (hd : Odd d) : K.eulerChar = 0 := by
  have heval := congrArg (Polynomial.eval (-1)) h.sum_faceCount_neg_one_sub_X_pow
  rw [← Polynomial.coe_evalRingHom] at heval
  simp only [map_sum, map_mul, map_sub, map_neg, map_one, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, sub_neg_eq_add, neg_add_cancel] at heval
  have hlhs : ∑ x ∈ Finset.range (d + 1), (K.faceCount x : ℤ) * (0 : ℤ) ^ (x + 1) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp
  have hrhs : ∑ x ∈ Finset.range (d + 1), (K.faceCount x : ℤ) * (-1 : ℤ) ^ (x + 1) =
      -K.eulerChar := by
    rw [eulerChar_eq_sum_faceCount h.finite_faces (fun _ hσ ↦ h.card_le hσ),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
  rw [hlhs, hrhs, hd.neg_one_pow] at heval
  linarith

private lemma sum_powerset_X_mul_one_sub_X {α : Type*} (τ : Finset α) :
    ∑ σ ∈ τ.powerset,
        (Polynomial.X : Polynomial ℤ) ^ σ.card * (1 - Polynomial.X) ^ (τ.card - σ.card) = 1 := by
  classical
  have hprod :=
    Finset.prod_add (fun _ ↦ (Polynomial.X : Polynomial ℤ)) (fun _ ↦ 1 - Polynomial.X) τ
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.prod_const] at hprod
  refine (Finset.sum_congr rfl fun σ hσ ↦ ?_).trans hprod.symm
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hσ)]

private lemma neg_one_pow_sub_eq_mul {a b : ℕ} (hba : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  calc (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ (a - b) * ((-1 : ℤ) * (-1 : ℤ)) ^ b := by norm_num
    _ = ((-1 : ℤ) ^ (a - b) * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by rw [mul_pow, mul_assoc]
    _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]

/-- Novik–Swartz `h`-polynomial reciprocity for a semi-Eulerian complex `K` of dimension `d`:
`(∑_{j = 0}^{d + 1} \tilde{f}_j(K) (X - 1)^{d + 1 - j}) - H_{K, d + 1}(X) =
  (χ(K) - (1 + (-1)^d)) (1 - X)^{d + 1}`. -/
theorem IsSemiEulerian.sum_augFaceCount_X_sub_one_pow_sub_hPolynomial
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (h : IsSemiEulerian K d) :
    (∑ j ∈ Finset.range (d + 2),
        Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (d + 1 - j)) -
      K.hPolynomial (d + 1) =
    Polynomial.C (K.eulerChar - (1 + (-1 : ℤ) ^ d)) * (1 - Polynomial.X) ^ (d + 1) := by
  let r := d + 1
  have hK : K.faces.Finite := h.finite_faces
  have hd : ∀ σ ∈ K, σ.card ≤ r := fun _ hσ ↦ h.card_le hσ
  let A : Finset (Finset ι) := insert ∅ hK.toFinset
  have hA : ∀ σ, σ ∈ A ↔ σ = ∅ ∨ σ ∈ K := fun σ ↦ by
    simp [A, Set.Finite.mem_toFinset, mem_faces_iff]
  have hlhs : ∑ j ∈ Finset.range (r + 1),
      Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (r - j) =
      ∑ τ ∈ A, (Polynomial.X - 1 : Polynomial ℤ) ^ (r - τ.card) := by
    rw [sum_augFaces_eq_sum_range hA hd (fun j ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (r - j))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul]
  let term (σ τ : Finset ι) : Polynomial ℤ :=
    Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (r - σ.card) *
      Polynomial.C ((-1 : ℤ) ^ (r - σ.card) * (-1 : ℤ) ^ (τ.card - σ.card))
  have hexpand : ∀ τ ∈ A, (Polynomial.X - 1 : Polynomial ℤ) ^ (r - τ.card) =
      ∑ σ ∈ A, if σ ⊆ τ then term σ τ else 0 := fun τ hτ ↦ by
    have hτle : τ.card ≤ r := ((hA τ).mp hτ).elim (fun h0 ↦ by simp [h0]) (hd τ)
    have hpowset : τ.powerset = A.filter (· ⊆ τ) := by
      ext σ; simp only [Finset.mem_powerset, Finset.mem_filter, hA]
      refine ⟨fun hsub ↦ ⟨?_, hsub⟩, fun hsub ↦ hsub.2⟩
      rcases σ.eq_empty_or_nonempty with rfl | hσne
      · exact Or.inl rfl
      · exact ((hA τ).mp hτ).elim
          (fun h0 ↦ absurd (Finset.subset_empty.mp (h0 ▸ hsub)) hσne.ne_empty)
          (fun hτK ↦ Or.inr ((K.isRelLowerSet_faces hτK).2 hsub hσne))
    have hsub1 : (Polynomial.X - 1 : Polynomial ℤ) ^ (r - τ.card) =
        Polynomial.C ((-1 : ℤ) ^ (r - τ.card)) * (1 - Polynomial.X) ^ (r - τ.card) := by
      rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.C (-1) * (1 - Polynomial.X) by
        simp [sub_eq_add_neg, add_comm], mul_pow, ← map_pow]
    calc (Polynomial.X - 1 : Polynomial ℤ) ^ (r - τ.card)
        = (Polynomial.X - 1) ^ (r - τ.card) *
            ∑ σ ∈ τ.powerset, Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (τ.card - σ.card) := by
          rw [sum_powerset_X_mul_one_sub_X, mul_one]
      _ = ∑ σ ∈ A, if σ ⊆ τ then term σ τ else 0 := by
          rw [hpowset, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ hσf ↦ ?_
          have hστ : σ ⊆ τ := (Finset.mem_filter.mp hσf).2
          have hσle : σ.card ≤ τ.card := Finset.card_le_card hστ
          have hsign : (-1 : ℤ) ^ (r - τ.card) =
              (-1 : ℤ) ^ (r - σ.card) * (-1 : ℤ) ^ (τ.card - σ.card) := by
            rw [show r - τ.card = (r - σ.card) - (τ.card - σ.card) by omega,
              neg_one_pow_sub_eq_mul (by omega)]
          have hp : (1 - Polynomial.X : Polynomial ℤ) ^ (r - τ.card) *
              (1 - Polynomial.X) ^ (τ.card - σ.card) = (1 - Polynomial.X) ^ (r - σ.card) := by
            rw [← pow_add, show (r - τ.card) + (τ.card - σ.card) = r - σ.card by omega]
          dsimp only [term]; rw [hsub1, hsign, ← hp]; ring
  change (∑ j ∈ Finset.range (r + 1),
      Polynomial.C (K.augFaceCount j : ℤ) * (Polynomial.X - 1) ^ (r - j)) -
    K.hPolynomial r =
    Polynomial.C (K.eulerChar - (1 + (-1 : ℤ) ^ d)) * (1 - Polynomial.X) ^ r
  rw [hlhs, hPolynomial_eq_sum_augFaces hA hd, Finset.sum_congr rfl hexpand, Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  have hnotMem : (∅ : Finset ι) ∉ hK.toFinset := fun h0 ↦
    Finset.not_nonempty_empty (K.isRelLowerSet_faces (hK.mem_toFinset.mp h0)).1
  rw [Finset.sum_insert hnotMem]
  have htail : ∑ σ ∈ hK.toFinset,
      ((∑ τ ∈ A, if σ ⊆ τ then term σ τ else 0) -
        Polynomial.X ^ σ.card * (1 - Polynomial.X) ^ (r - σ.card)) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hσK : σ ∈ K := hK.mem_toFinset.mp hσ
    rw [← Finset.sum_filter]; dsimp only [term]
    rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
      sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK (Or.inr hσK),
      h.one_sub_eulerChar_link hσK, ← mul_pow]
    norm_num
  rw [htail, add_zero, ← Finset.sum_filter]; dsimp only [term]
  rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
    sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hK (Or.inl rfl)]
  simp only [Finset.card_empty, pow_zero, Nat.sub_zero, one_mul, link_empty]
  have hscalar : (-1 : ℤ) ^ r * (1 - K.eulerChar) - 1 = K.eulerChar - (1 + (-1 : ℤ) ^ d) := by
    rcases Nat.even_or_odd d with heven | hodd
    · rw [heven.neg_one_pow, show (-1 : ℤ) ^ r = (-1 : ℤ) ^ d * (-1) by rw [pow_succ],
        heven.neg_one_pow]; ring
    · rw [h.eulerChar_eq_zero_of_odd hodd, hodd.neg_one_pow,
        show (-1 : ℤ) ^ r = (-1 : ℤ) ^ d * (-1) by rw [pow_succ], hodd.neg_one_pow]; ring
  rw [← hscalar, map_sub, map_one]; ring

private lemma coeff_one_sub_X_pow_of_le {m n : ℕ} (hn : n ≤ m) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ m).coeff n = (-1 : ℤ) ^ n * (m.choose n : ℤ) := by
  rw [show (1 - Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X + 1 by
      simp [sub_eq_neg_add],
    (Commute.all (Polynomial.C (-1) * Polynomial.X : Polynomial ℤ) 1).add_pow,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_mul_C, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjn
    rw [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_mul_C, Polynomial.coeff_C_mul_X_pow, ite_eq_right hjn.symm, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem

/-- Novik–Swartz `h`-vector reciprocity: for a semi-Eulerian complex `K` of dimension `d` and
`n ≤ d + 1`,
`h_{d + 1 - n}(K, d + 1) - h_n(K, d + 1) = (-1)^n \binom{d + 1}{n} (χ(K) - (1 + (-1)^d))`. -/
theorem IsSemiEulerian.hNumber_sub_eq {K : PreAbstractSimplicialComplex ι} {d n : ℕ}
    (h : IsSemiEulerian K d) (hn : n ≤ d + 1) :
    K.hNumber (d + 1) (d + 1 - n) - K.hNumber (d + 1) n =
      (-1 : ℤ) ^ n * ((d + 1).choose n : ℤ) * (K.eulerChar - (1 + (-1 : ℤ) ^ d)) := by
  have hc := congrArg (fun p ↦ p.coeff n) h.sum_augFaceCount_X_sub_one_pow_sub_hPolynomial
  rw [Polynomial.coeff_sub, coeff_sum_augFaceCount_X_sub_one_pow hn, coeff_hPolynomial,
    Polynomial.coeff_C_mul, coeff_one_sub_X_pow_of_le hn] at hc
  linarith

private lemma coeff_neg_one_sub_X_pow (m k : ℕ) :
    ((-1 - Polynomial.X : Polynomial ℤ) ^ m).coeff k =
      if k ≤ m then (-1 : ℤ) ^ m * (m.choose k : ℤ) else 0 := by
  rw [show (-1 - Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * (Polynomial.X + 1) by
      simp; ring,
    mul_pow, ← map_pow, Polynomial.coeff_C_mul,
    (Commute.all (Polynomial.X : Polynomial ℤ) 1).add_pow, Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) :
      ((Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (m - j) * (m.choose j : Polynomial ℤ)).coeff k =
        if k = j then (m.choose j : ℤ) else 0 := by
    rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · exact fun _ _ hjk ↦ ite_eq_right hjk.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
  · rw [ite_eq_right hk,
      Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega),
      mul_zero]

/-- Codimension-one ridge identity: for every semi-Eulerian complex `K` of dimension `d ≥ 1`,
`2 * f_{d - 1}(K) = (d + 1) * f_d(K)`. -/
theorem IsSemiEulerian.two_mul_faceCount_pred_eq {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (h : IsSemiEulerian K d) (hd : 1 ≤ d) :
    2 * K.faceCount (d - 1) = (d + 1) * K.faceCount d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hc := congrArg (fun p ↦ p.coeff (m + 1)) h.sum_faceCount_neg_one_sub_X_pow
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_succ] at hc
  have hlow : ∑ x ∈ Finset.range m,
      (Polynomial.C (K.faceCount x : ℤ) * (-1 - Polynomial.X) ^ (x + 1)).coeff (m + 1) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Polynomial.coeff_C_mul, coeff_neg_one_sub_X_pow,
        ite_eq_right (by have := Finset.mem_range.mp hx; omega), mul_zero]
  have hrhs_sum : (∑ n ∈ Finset.range (m + 2),
      Polynomial.C (K.faceCount n : ℤ) * (Polynomial.X : Polynomial ℤ) ^ (n + 1)).coeff (m + 1) =
      (K.faceCount m : ℤ) := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro n _ hnm
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hlow, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    coeff_neg_one_sub_X_pow (m + 1) (m + 1), ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one,
    mul_one, coeff_neg_one_sub_X_pow (m + 2) (m + 1), ite_eq_left (by omega),
    Nat.choose_succ_self_right, Polynomial.coeff_sub, Polynomial.coeff_C,
    ite_eq_right (Nat.succ_ne_zero m), zero_sub, Polynomial.coeff_C_mul, hrhs_sum] at hc
  have hpow3 : (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) := by rw [pow_succ]; ring
  rw [hpow3] at hc
  let u : ℤ := (-1 : ℤ) ^ (m + 1)
  have hu : u * u = 1 := by dsimp [u]; rw [← mul_pow]; norm_num
  change (K.faceCount m : ℤ) * u + (K.faceCount (m + 1) : ℤ) * (-u * ((m + 1 + 1 : ℕ) : ℤ)) =
    -(u * (K.faceCount m : ℤ)) at hc
  have hint : 2 * (K.faceCount m : ℤ) = ((m + 1 + 1 : ℕ) : ℤ) * (K.faceCount (m + 1) : ℤ) := by
    linear_combination u * hc -
      (2 * (K.faceCount m : ℤ) - ((m + 1 + 1 : ℕ) : ℤ) * (K.faceCount (m + 1) : ℤ)) * hu
  simpa using (by exact_mod_cast hint : 2 * K.faceCount m = (m + 1 + 1) * K.faceCount (m + 1))

end NovikSwartz

/-! ### 4. Disjoint unions and concrete separation witnesses -/

section Witnesses

private lemma disjoint_toFinset_map_inl_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : (K.map (Sum.inl : α → α ⊕ β)).faces.Finite)
    (hL : (L.map (Sum.inr : β → α ⊕ β)).faces.Finite) :
    Disjoint hK.toFinset hL.toFinset := by
  refine Finset.disjoint_left.mpr fun ω hω1 hω2 ↦ ?_
  obtain ⟨σ, hσK, rfl⟩ := mem_map_iff.mp (hK.mem_toFinset.mp hω1)
  obtain ⟨τ, _, hτ⟩ := mem_map_iff.mp (hL.mem_toFinset.mp hω2)
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσK).1
  have hmem : Sum.inl x ∈ τ.image (Sum.inr : β → α ⊕ β) :=
    hτ ▸ Finset.mem_image_of_mem Sum.inl hx
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
  exact Sum.inr_ne_inl hy

/-- The Euler characteristic of a disjoint union `K.map Sum.inl ⊔ L.map Sum.inr` of finite
precomplexes is `χ(K) + χ(L)`. -/
theorem eulerChar_map_inl_sup_map_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (K.map Sum.inl ⊔ L.map Sum.inr).eulerChar = K.eulerChar + L.eulerChar := by
  have hK' : (K.map (Sum.inl : α → α ⊕ β)).faces.Finite :=
    (finite_faces_map_iff_of_injective Sum.inl Sum.inl_injective).mpr hK
  have hL' : (L.map (Sum.inr : β → α ⊕ β)).faces.Finite :=
    (finite_faces_map_iff_of_injective Sum.inr Sum.inr_injective).mpr hL
  have hU : (K.map Sum.inl ⊔ L.map Sum.inr).faces.Finite := hK'.union hL'
  have hto : hU.toFinset = hK'.toFinset ∪ hL'.toFinset := by
    ext ω; simp [Set.Finite.mem_toFinset, mem_faces_iff]
  rw [eulerChar_eq_sum_toFinset hU, hto,
    Finset.sum_union (disjoint_toFinset_map_inl_inr hK' hL'),
    ← eulerChar_eq_sum_toFinset hK', ← eulerChar_eq_sum_toFinset hL',
    eulerChar_map_of_injective Sum.inl_injective, eulerChar_map_of_injective Sum.inr_injective]

private lemma link_map_inl_sup_map_inr_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {σ : Finset α} (hσ : σ ∈ K) :
    link (K.map Sum.inl ⊔ L.map Sum.inr) (σ.image Sum.inl) =
      (link K σ).map Sum.inl := by
  rw [link_map_image Sum.inl_injective]
  refine SetLike.ext fun ρ ↦ ?_
  simp only [mem_link_nonempty, mem_sup]
  refine ⟨fun ⟨hne, hdis, hmem⟩ ↦ ⟨hne, hdis, hmem.resolve_right fun hr ↦ ?_⟩,
    fun ⟨hne, hdis, hl⟩ ↦ ⟨hne, hdis, Or.inl hl⟩⟩
  obtain ⟨τ, _, hτ⟩ := mem_map_iff.mp hr
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
  have hin : Sum.inl x ∈ τ.image (Sum.inr : β → α ⊕ β) :=
    hτ ▸ Finset.mem_union_right ρ (Finset.mem_image_of_mem Sum.inl hx)
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hin
  exact Sum.inr_ne_inl hy

private lemma link_map_inl_sup_map_inr_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {τ : Finset β} (hτ : τ ∈ L) :
    link (K.map Sum.inl ⊔ L.map Sum.inr) (τ.image Sum.inr) =
      (link L τ).map Sum.inr := by
  rw [link_map_image Sum.inr_injective]
  refine SetLike.ext fun ρ ↦ ?_
  simp only [mem_link_nonempty, mem_sup]
  refine ⟨fun ⟨hne, hdis, hmem⟩ ↦ ⟨hne, hdis, hmem.resolve_left fun hl ↦ ?_⟩,
    fun ⟨hne, hdis, hr⟩ ↦ ⟨hne, hdis, Or.inr hr⟩⟩
  obtain ⟨σ, _, hσ⟩ := mem_map_iff.mp hl
  obtain ⟨y, hy⟩ := (L.isRelLowerSet_faces hτ).1
  have hin : Sum.inr y ∈ σ.image (Sum.inl : α → α ⊕ β) :=
    hσ ▸ Finset.mem_union_right ρ (Finset.mem_image_of_mem Sum.inr hy)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hin
  exact Sum.inl_ne_inr hx

/-- Vertex-disjoint union preserves `IsSemiEulerian` at the same dimension `d`. -/
theorem IsSemiEulerian.map_inl_sup_map_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {d : ℕ}
    (hK : IsSemiEulerian K d) (hL : IsSemiEulerian L d) :
    IsSemiEulerian (K.map Sum.inl ⊔ L.map Sum.inr) d := by
  have hK' : IsSemiEulerian (K.map (Sum.inl : α → α ⊕ β)) d :=
    (isSemiEulerian_map_iff Sum.inl_injective).mpr hK
  have hL' : IsSemiEulerian (L.map (Sum.inr : β → α ⊕ β)) d :=
    (isSemiEulerian_map_iff Sum.inr_injective).mpr hL
  refine isSemiEulerian_iff_one_sub_eulerChar_link.mpr ⟨hK'.finite_faces.union hL'.finite_faces,
    isPure_iff.mpr fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
  · rcases mem_sup.mp hω with hωK | hωL
    · obtain ⟨η, hη, hsub, hc⟩ := hK'.isPure.exists_coface hωK
      exact ⟨η, mem_sup.mpr (Or.inl hη), hsub, hc⟩
    · obtain ⟨η, hη, hsub, hc⟩ := hL'.isPure.exists_coface hωL
      exact ⟨η, mem_sup.mpr (Or.inr hη), hsub, hc⟩
  · rcases mem_sup.mp hω with hωK | hωL
    · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hωK
      rw [link_map_inl_sup_map_inr_left hσ, eulerChar_map_of_injective Sum.inl_injective,
        Finset.card_image_of_injective σ Sum.inl_injective]
      exact hK.one_sub_eulerChar_link hσ
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hωL
      rw [link_map_inl_sup_map_inr_right hτ, eulerChar_map_of_injective Sum.inr_injective,
        Finset.card_image_of_injective τ Sum.inr_injective]
      exact hL.one_sub_eulerChar_link hτ

/-- The vertex-disjoint union of two tetrahedral `2`-spheres on `Fin 4 ⊕ Fin 4`. -/
def disjointTwoSpheres : PreAbstractSimplicialComplex (Fin 4 ⊕ Fin 4) :=
  (simplexBoundary (Finset.univ : Finset (Fin 4))).map Sum.inl ⊔
    (simplexBoundary (Finset.univ : Finset (Fin 4))).map Sum.inr

/-- Definitional equation for `PaperLib.PreAbstractSimplicialComplex.disjointTwoSpheres`. -/
theorem disjointTwoSpheres_def :
    disjointTwoSpheres =
      (simplexBoundary (Finset.univ : Finset (Fin 4))).map Sum.inl ⊔
        (simplexBoundary (Finset.univ : Finset (Fin 4))).map Sum.inr := by rfl

/-- `disjointTwoSpheres` is semi-Eulerian of dimension `2`. -/
theorem isSemiEulerian_disjointTwoSpheres : IsSemiEulerian disjointTwoSpheres 2 := by
  have hs : IsSemiEulerian (simplexBoundary (Finset.univ : Finset (Fin 4))) 2 :=
    isSemiEulerian_simplexBoundary (by simp)
  exact hs.map_inl_sup_map_inr hs

/-- `disjointTwoSpheres` has combinatorial Euler characteristic `4`. -/
theorem eulerChar_disjointTwoSpheres : disjointTwoSpheres.eulerChar = 4 := by
  rw [disjointTwoSpheres_def, eulerChar_map_inl_sup_map_inr
    (finite_faces_simplexBoundary _) (finite_faces_simplexBoundary _),
    eulerChar_simplexBoundary (d := 3) (by simp)]
  norm_num

/-- `disjointTwoSpheres` is not an Eulerian sphere complex of rank `3` (`χ = 4 ≠ 2`). -/
theorem not_isEulerianSphere_disjointTwoSpheres : ¬ disjointTwoSpheres.IsEulerianSphere 3 := by
  rw [isSemiEulerian_disjointTwoSpheres.isEulerianSphere_iff, eulerChar_disjointTwoSpheres]
  norm_num

/-- The two-edge path `twoEdgePath` (`f_0 = 3`, `f_1 = 2`) is pure of dimension `1` but not
semi-Eulerian of dimension `1`. -/
theorem not_isSemiEulerian_twoEdgePath : ¬ IsSemiEulerian twoEdgePath 1 := fun h ↦ by
  have h2 := h.two_mul_faceCount_pred_eq le_rfl
  rw [Nat.sub_self, faceCount_twoEdgePath_zero, faceCount_twoEdgePath_one] at h2
  omega

end Witnesses

end PaperLib.PreAbstractSimplicialComplex

end
