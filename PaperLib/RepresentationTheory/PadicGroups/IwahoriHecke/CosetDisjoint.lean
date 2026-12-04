module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.CosetValuation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Bruhat–Iwahori Double-Coset Disjointness and Single-Step Left-Coset Decompositions

Building on the valuation uniqueness theory of `CosetValuation`, this module proves pairwise
disjointness of Bruhat–Iwahori double cosets $I_n(F) \dot{w}_\varpi I_n(F) \subseteq
\mathrm{GL}_n(F)$ across $\widetilde{W}_n = X_*(T_n) \rtimes S_n$, constructs the induced
left-coset quotient family $I_n(F) \dot{w}_\varpi I_n(F) / I_n(F) \subseteq \mathrm{GL}_n(F) /
I_n(F)$, and establishes explicit residue-field-indexed left-coset decompositions for every simple
finite reflection $s_i$ and the lowest-alcove affine reflection $s_{\mathrm{aff}}$ across all ranks
$n \in \mathbb{N}$:

1. **Double-coset sharpness and pairwise disjointness**: exact equality characterization
   `PadicGroups.iwahoriDoubleCosetSet_eq_iff` ($I_n(F) \dot{w}_{1,\varpi} I_n(F) =
   I_n(F) \dot{w}_{2,\varpi} I_n(F) \iff w_1 = w_2$), pairwise disjointness
   `PadicGroups.pairwiseDisjoint_iwahoriDoubleCosetSet`, and the left-coset quotient carrier
   `PadicGroups.iwahoriDoubleCosetLeftQuotient` with
   `PadicGroups.pairwiseDisjoint_iwahoriDoubleCosetLeftQuotient`.
2. **Pointed residue lift and finite simple-reflection left cosets**: a pointed section
   `PadicGroups.simpleReflCosetResidueLift` ($k_F \to \mathcal{O}_F$ with $0 \mapsto 0$), the upper
   root transvection `PadicGroups.simpleReflCosetFiniteUpper` ($1 + \widetilde{x} E_{i, i+1}$),
   unique factorization `PadicGroups.simpleReflCosetFinite_existsUnique` of every element in
   $I_n(F) \dot{s}_i I_n(F)$, and the canonical bijection
   `PadicGroups.simpleReflCosetFiniteQuotientEquiv` ($k_F \simeq I_n(F) \dot{s}_i I_n(F) / I_n(F)$).
3. **Lowest-alcove affine simple-reflection left cosets**: for $2 \le n$, the lower affine root
   transvection `PadicGroups.simpleReflCosetAffineLower` ($1 + \widetilde{x} \varpi E_{n-1, 0}$),
   unique factorization `PadicGroups.simpleReflCosetAffine_existsUnique_of_irreducible` and
   `PadicGroups.simpleReflCosetAffine_existsUnique` of every element in
   $I_n(F) \dot{s}_{\mathrm{aff},\varpi} I_n(F)$, and the canonical bijection
   `PadicGroups.simpleReflCosetAffineQuotientEquiv`
   ($k_F \simeq I_n(F) \dot{s}_{\mathrm{aff},\varpi} I_n(F) / I_n(F)$).

## Main declarations

* `PadicGroups.iwahoriDoubleCosetSet_eq_iff_of_irreducible`,
  `PadicGroups.iwahoriDoubleCosetSet_eq_iff`,
  `PadicGroups.disjoint_iwahoriDoubleCosetSet`,
  `PadicGroups.pairwiseDisjoint_iwahoriDoubleCosetSet`
* `PadicGroups.iwahoriDoubleCosetLeftQuotient`,
  `PadicGroups.pairwiseDisjoint_iwahoriDoubleCosetLeftQuotient`
* `PadicGroups.simpleReflCosetResidueLift`, `PadicGroups.simpleReflCosetFinite_index_ne`,
  `PadicGroups.simpleReflCosetFiniteUpper`,
  `PadicGroups.simpleReflCosetFinite_existsUnique_of_section`,
  `PadicGroups.simpleReflCosetFinite_existsUnique`,
  `PadicGroups.simpleReflCosetFiniteQuotientEquiv`,
  `PadicGroups.simpleReflCosetFinite_natCard_leftQuotient`
* `PadicGroups.simpleReflCosetAffine_index_ne`, `PadicGroups.simpleReflCosetAffineLower`,
  `PadicGroups.simpleReflCosetAffine_existsUnique_of_section_of_irreducible`,
  `PadicGroups.simpleReflCosetAffine_existsUnique_of_irreducible`,
  `PadicGroups.simpleReflCosetAffine_existsUnique`,
  `PadicGroups.simpleReflCosetAffineQuotientEquivOfIrreducible`,
  `PadicGroups.simpleReflCosetAffineQuotientEquiv`,
  `PadicGroups.simpleReflCosetAffine_natCard_leftQuotient`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, §2, Propositions 2.4–2.6.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
-/

@[expose] public section

namespace PadicGroups

open Function Matrix ValuativeRel IsLocalRing
open scoped Pointwise

/-! ### 1. Local Matrix and Reflection Helpers -/

section ReflectionHelpers

private lemma monomialGL_eq_diagGL_mul_permutationGL {G : Type*} [Field G] (ϖ : Gˣ) {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    monomialGL ϖ w =
      TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) * TauCeti.permutationGL w.perm :=
  rfl

private lemma simpleFiniteRefl_coweight {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).coweight = 0 :=
  rfl

private lemma simpleFiniteRefl_perm {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).perm = Equiv.swap i ⟨i.val + 1, hi⟩ :=
  rfl

private lemma affineRefl_coweight_apply (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    (affineRefl n hn).coweight k =
      if k.val = 0 then -1 else if k.val = n - 1 then 1 else 0 :=
  rfl

private lemma affineRefl_perm (n : ℕ) (hn : 2 ≤ n) :
    (affineRefl n hn).perm = Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
  rfl

private lemma transvectionUnit_inv_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) (c : R) (g : GL (Fin n) R) (r k : Fin n) :
    (((TauCeti.transvectionUnit hab c)⁻¹ * g : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) r k =
      g.1 r k - if r = a then c * g.1 b k else 0 := by
  rw [TauCeti.transvectionUnit_inv, Units.val_mul,
    TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mul, Matrix.one_mul,
    Matrix.add_apply]
  by_cases hra : r = a
  · subst hra
    simp [Matrix.mul_apply, Matrix.single_apply, sub_eq_add_neg]
  · have har : a ≠ r := Ne.symm hra
    simp [Matrix.mul_apply, hra, har]

private lemma monomialGL_simpleFiniteRefl_eq_permutationGL {G : Type*} [Field G] (ϖ : Gˣ)
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    monomialGL ϖ (simpleFiniteRefl i hi) =
      TauCeti.permutationGL (k := G) (Equiv.swap i ⟨i.val + 1, hi⟩) := by
  rw [monomialGL_eq_diagGL_mul_permutationGL, simpleFiniteRefl_coweight, simpleFiniteRefl_perm]
  have hdiag : (fun k : Fin n ↦ ϖ ^ ((0 : CoweightLattice n) k)) = (1 : Fin n → Gˣ) := by
    funext _
    simp
  rw [hdiag, map_one, one_mul]

private lemma monomialGL_affineRefl_inv {G : Type*} [Field G] (ϖ : Gˣ) (n : ℕ) (hn : 2 ≤ n) :
    (monomialGL ϖ (affineRefl n hn))⁻¹ = monomialGL ϖ (affineRefl n hn) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, affineRefl_mul_self, map_one]

private lemma monomialGL_affineRefl_conj_apply {G : Type*} [Field G] (ϖ : Gˣ)
    (n : ℕ) (hn : 2 ≤ n) (M : GL (Fin n) G) (r k : Fin n) :
    (((monomialGL ϖ (affineRefl n hn))⁻¹ * M * monomialGL ϖ (affineRefl n hn) :
        GL (Fin n) G) : Matrix (Fin n) (Fin n) G) r k =
      (ϖ : G) ^ ((affineRefl n hn).coweight r) *
        M.1 (Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ r)
          (Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ k) *
        (ϖ : G) ^ ((affineRefl n hn).coweight
          (Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩ k)) := by
  rw [monomialGL_affineRefl_inv, iwahoriDoubleCoset_mul_monomialGL_apply,
    iwahoriDoubleCoset_monomialGL_mul_apply, affineRefl_perm, Equiv.swap_inv]

end ReflectionHelpers

section IntegralHomHelpers

variable {F : Type*} [Field F] [ValuativeRel F]

private lemma coe_integralGLHom_apply {n : ℕ} (g : GL (Fin n) 𝒪[F]) (i j : Fin n) :
    ((integralGLHom F n g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = (g.1 i j : F) :=
  rfl

private lemma coe_residueGLHom_apply {n : ℕ} (g : GL (Fin n) 𝒪[F]) (i j : Fin n) :
    ((residueGLHom F n g : GL (Fin n) 𝓀[F]) : Matrix (Fin n) (Fin n) 𝓀[F]) i j =
      IsLocalRing.residue 𝒪[F] (g.1 i j) :=
  rfl

private lemma mem_iwahoriSubgroup_iff_exists {n : ℕ} {g : GL (Fin n) F} :
    g ∈ iwahoriSubgroup F n ↔ ∃ g₀ ∈ iwahoriIntSubgroup F n, integralGLHom F n g₀ = g :=
  Iff.rfl

private lemma integralGLHom_transvectionUnit {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : 𝒪[F]) :
    integralGLHom F n (TauCeti.transvectionUnit hab c) =
      TauCeti.transvectionUnit hab (c : F) :=
  TauCeti.map_transvectionUnit (algebraMap 𝒪[F] F) hab c

private lemma integralGLHom_permutationGL {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    integralGLHom F n (TauCeti.permutationGL (k := 𝒪[F]) σ) =
      TauCeti.permutationGL (k := F) σ :=
  TauCeti.map_permutationGL (algebraMap 𝒪[F] F) σ

private lemma isUnit_iff_residue_ne_zero {x : 𝒪[F]} :
    IsUnit x ↔ IsLocalRing.residue 𝒪[F] x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  exact not_congr (IsLocalRing.residue_eq_zero_iff x).symm

end IntegralHomHelpers

/-! ### 2. Bruhat–Iwahori Double-Coset Equality Iff and Pairwise Disjointness -/

section DisjointnessDVR

variable {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]

/-- Over a discrete valuation ring where `ϖ` lifts to an irreducible element `ϖ₀ : 𝒪[F]`, two
Bruhat–Iwahori double cosets coincide iff their Weyl indices are equal. -/
theorem iwahoriDoubleCosetSet_eq_iff_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} :
    iwahoriDoubleCosetSet F ϖ w₁ = iwahoriDoubleCosetSet F ϖ w₂ ↔ w₁ = w₂ := by
  constructor
  · intro heq
    have hmem : monomialGL ϖ w₁ ∈ iwahoriDoubleCosetSet F ϖ w₂ := by
      rw [← heq]
      exact monomialGL_mem_iwahoriDoubleCosetSet ϖ w₁
    rcases (mem_iwahoriDoubleCosetSet_iff ϖ).mp hmem with ⟨h₁', hh₁', h₂', hh₂', hm⟩
    have hm' : (1 : GL (Fin n) F) * monomialGL ϖ w₁ * 1 = h₁' * monomialGL ϖ w₂ * h₂' := by
      simpa using hm
    exact eq_of_iwahori_mul_monomialGL_mul_iwahori_eq_of_irreducible hϖ₀ hϖ
      (iwahoriSubgroup F n).one_mem (iwahoriSubgroup F n).one_mem hh₁' hh₂' hm'
  · rintro rfl
    rfl

/-- Distinct extended affine Weyl elements yield disjoint Bruhat–Iwahori double cosets over a
discrete valuation ring. -/
theorem disjoint_iwahoriDoubleCosetSet_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} (hne : w₁ ≠ w₂) :
    Disjoint (iwahoriDoubleCosetSet F ϖ w₁) (iwahoriDoubleCosetSet F ϖ w₂) := by
  by_contra hnot
  exact hne ((iwahoriDoubleCosetSet_eq_iff_of_irreducible hϖ₀ hϖ).mp
    (iwahoriDoubleCosetSet_eq_of_not_disjoint ϖ hnot))

/-- Disjointness of Bruhat–Iwahori double cosets over a discrete valuation ring is equivalent to
inequality of their extended affine Weyl indices. -/
theorem disjoint_iwahoriDoubleCosetSet_iff_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} :
    Disjoint (iwahoriDoubleCosetSet F ϖ w₁) (iwahoriDoubleCosetSet F ϖ w₂) ↔ w₁ ≠ w₂ := by
  refine ⟨fun hdisj h ↦ ?_, disjoint_iwahoriDoubleCosetSet_of_irreducible hϖ₀ hϖ⟩
  subst h
  exact (iwahoriDoubleCosetSet_nonempty ϖ w₁).ne_empty (disjoint_self.mp hdisj)

/-- Pairwise disjointness of the Bruhat–Iwahori double-coset family indexed by
`ExtendedAffineWeyl n` over a discrete valuation ring. -/
theorem pairwiseDisjoint_iwahoriDoubleCosetSet_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F)) {n : ℕ} :
    Pairwise (Disjoint on iwahoriDoubleCosetSet F ϖ (n := n)) :=
  fun _ _ hne ↦ disjoint_iwahoriDoubleCosetSet_of_irreducible hϖ₀ hϖ hne

end DisjointnessDVR

section DisjointnessLocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Over a non-archimedean local field with uniformizer `ϖ`, two Bruhat–Iwahori double cosets
coincide if and only if their extended affine Weyl indices are equal. -/
theorem iwahoriDoubleCosetSet_eq_iff {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} :
    iwahoriDoubleCosetSet F ϖ w₁ = iwahoriDoubleCosetSet F ϖ w₂ ↔ w₁ = w₂ := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact iwahoriDoubleCosetSet_eq_iff_of_irreducible hϖ₀ hϖ_coe

/-- Distinct extended affine Weyl elements yield disjoint Bruhat–Iwahori double cosets over a
non-archimedean local field. -/
theorem disjoint_iwahoriDoubleCosetSet {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} (hne : w₁ ≠ w₂) :
    Disjoint (iwahoriDoubleCosetSet F ϖ w₁) (iwahoriDoubleCosetSet F ϖ w₂) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact disjoint_iwahoriDoubleCosetSet_of_irreducible hϖ₀ hϖ_coe hne

/-- Disjointness of Bruhat–Iwahori double cosets over a non-archimedean local field is equivalent
to inequality of their Weyl indices. -/
theorem disjoint_iwahoriDoubleCosetSet_iff {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} {w₁ w₂ : ExtendedAffineWeyl n} :
    Disjoint (iwahoriDoubleCosetSet F ϖ w₁) (iwahoriDoubleCosetSet F ϖ w₂) ↔ w₁ ≠ w₂ := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact disjoint_iwahoriDoubleCosetSet_iff_of_irreducible hϖ₀ hϖ_coe

/-- **Pairwise disjointness of Bruhat–Iwahori double cosets** over a non-archimedean local field:
for any uniformizer `ϖ`, the family `w ↦ iwahoriDoubleCosetSet F ϖ w` is pairwise disjoint on
`ExtendedAffineWeyl n` for every `n : ℕ`. -/
theorem pairwiseDisjoint_iwahoriDoubleCosetSet {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} :
    Pairwise (Disjoint on iwahoriDoubleCosetSet F ϖ (n := n)) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact pairwiseDisjoint_iwahoriDoubleCosetSet_of_irreducible hϖ₀ hϖ_coe

end DisjointnessLocalField

/-! ### 3. Left-Coset Quotient Subsets `I w I / I` Inside `GL_n(F) / I` -/

/-- Image `I_n(F) \dot{w}_ϖ I_n(F) / I_n(F)` of a Bruhat–Iwahori double coset in the left-coset
quotient `GL_n(F) ⧸ iwahoriSubgroup F n`. -/
noncomputable def iwahoriDoubleCosetLeftQuotient (F : Type*) [Field F] [ValuativeRel F]
    (ϖ : Fˣ) {n : ℕ} (w : ExtendedAffineWeyl n) :
    Set (Matrix.GeneralLinearGroup (Fin n) F ⧸ iwahoriSubgroup F n) :=
  QuotientGroup.mk '' iwahoriDoubleCosetSet F ϖ w

section LeftQuotientAPI

variable {F : Type*} [Field F] [ValuativeRel F] (ϖ : Fˣ) {n : ℕ}

/-- Because `iwahoriDoubleCosetSet F ϖ w` is right-`iwahoriSubgroup`-invariant, a left coset
`QuotientGroup.mk g` belongs to `iwahoriDoubleCosetLeftQuotient F ϖ w` iff `g` belongs to
`iwahoriDoubleCosetSet F ϖ w`. -/
@[simp]
theorem mem_iwahoriDoubleCosetLeftQuotient_mk_iff {w : ExtendedAffineWeyl n}
    {g : GL (Fin n) F} :
    (QuotientGroup.mk g : GL (Fin n) F ⧸ iwahoriSubgroup F n) ∈
        iwahoriDoubleCosetLeftQuotient F ϖ w ↔
      g ∈ iwahoriDoubleCosetSet F ϖ w := by
  refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  rintro ⟨g', hg', hq⟩
  have hg_eq : g = g' * ((g')⁻¹ * g) := by group
  rw [hg_eq]
  exact iwahoriDoubleCosetSet_mul_right_mem ϖ hg' (QuotientGroup.eq.mp hq)

/-- Every left-coset slice `iwahoriDoubleCosetLeftQuotient F ϖ w` contains the left coset of
`monomialGL ϖ w`. -/
theorem monomialGL_mk_mem_iwahoriDoubleCosetLeftQuotient (w : ExtendedAffineWeyl n) :
    (QuotientGroup.mk (monomialGL ϖ w) : GL (Fin n) F ⧸ iwahoriSubgroup F n) ∈
      iwahoriDoubleCosetLeftQuotient F ϖ w :=
  (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mpr (monomialGL_mem_iwahoriDoubleCosetSet ϖ w)

/-- At `w = 1`, `iwahoriDoubleCosetLeftQuotient F ϖ 1` is the singleton identity coset. -/
@[simp]
theorem iwahoriDoubleCosetLeftQuotient_one :
    iwahoriDoubleCosetLeftQuotient F ϖ (1 : ExtendedAffineWeyl n) =
      {(QuotientGroup.mk 1 : GL (Fin n) F ⧸ iwahoriSubgroup F n)} := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [mem_iwahoriDoubleCosetLeftQuotient_mk_iff, iwahoriDoubleCosetSet_one,
      Set.mem_singleton_iff, QuotientGroup.eq]
    simp

/-- Pairwise disjointness of `iwahoriDoubleCosetLeftQuotient F ϖ w` in `GL_n(F) / I_n(F)` over a
discrete valuation ring. -/
theorem pairwiseDisjoint_iwahoriDoubleCosetLeftQuotient_of_irreducible
    [IsDiscreteValuationRing 𝒪[F]] {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀)
    (hϖ : (ϖ₀ : F) = (ϖ : F)) :
    Pairwise (Disjoint on iwahoriDoubleCosetLeftQuotient F ϖ (n := n)) := by
  intro w₁ w₂ hne
  change Disjoint (iwahoriDoubleCosetLeftQuotient F ϖ w₁) (iwahoriDoubleCosetLeftQuotient F ϖ w₂)
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  induction q using QuotientGroup.induction_on with
  | H g =>
    exact Set.disjoint_left.mp
      (disjoint_iwahoriDoubleCosetSet_of_irreducible hϖ₀ hϖ hne)
      ((mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq₁)
      ((mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq₂)

end LeftQuotientAPI

section LeftQuotientLocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Pairwise disjointness of `iwahoriDoubleCosetLeftQuotient F ϖ w` in `GL_n(F) / I_n(F)` over a
non-archimedean local field. -/
theorem pairwiseDisjoint_iwahoriDoubleCosetLeftQuotient {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ} :
    Pairwise (Disjoint on iwahoriDoubleCosetLeftQuotient F ϖ (n := n)) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact pairwiseDisjoint_iwahoriDoubleCosetLeftQuotient_of_irreducible ϖ hϖ₀ hϖ_coe

end LeftQuotientLocalField

/-! ### 4. Pointed Residue-Field Lift and Finite Simple-Reflection Left Cosets -/

section ResidueLiftAndFiniteRefl

/-- Pointed section `k_F → 𝒪_F` of `IsLocalRing.residue 𝒪[F]` normalized by `0 ↦ 0`. -/
noncomputable def simpleReflCosetResidueLift (F : Type*) [Field F] [ValuativeRel F]
    (x : 𝓀[F]) : 𝒪[F] :=
  @ite 𝒪[F] (x = 0) (Classical.propDecidable (x = 0)) 0
    (Function.surjInv IsLocalRing.residue_surjective x)

section LiftProperties

variable (F : Type*) [Field F] [ValuativeRel F]

/-- Normalization `simpleReflCosetResidueLift F 0 = 0`. -/
@[simp]
theorem simpleReflCosetResidueLift_zero :
    simpleReflCosetResidueLift F 0 = 0 := by
  unfold simpleReflCosetResidueLift
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Section property `IsLocalRing.residue 𝒪[F] (simpleReflCosetResidueLift F x) = x`. -/
@[simp]
theorem simpleReflCosetResidueLift_residue (x : 𝓀[F]) :
    IsLocalRing.residue 𝒪[F] (simpleReflCosetResidueLift F x) = x := by
  unfold simpleReflCosetResidueLift
  split_ifs with hx
  · simp [hx]
  · exact Function.surjInv_eq IsLocalRing.residue_surjective x

/-- `simpleReflCosetResidueLift F` is injective. -/
theorem simpleReflCosetResidueLift_injective :
    Function.Injective (simpleReflCosetResidueLift F) :=
  Function.LeftInverse.injective (simpleReflCosetResidueLift_residue F)

/-- `simpleReflCosetResidueLift F x` lies in `𝓂[F]` iff `x = 0`. -/
theorem simpleReflCosetResidueLift_mem_maximalIdeal_iff (x : 𝓀[F]) :
    simpleReflCosetResidueLift F x ∈ 𝓂[F] ↔ x = 0 := by
  rw [← IsLocalRing.residue_eq_zero_iff, simpleReflCosetResidueLift_residue]

/-- Every nonzero residue class lifts via `simpleReflCosetResidueLift F` to a unit of `𝒪[F]`. -/
theorem simpleReflCosetResidueLift_isUnit_of_ne_zero {x : 𝓀[F]} (hx : x ≠ 0) :
    IsUnit (simpleReflCosetResidueLift F x) := by
  rw [isUnit_iff_residue_ne_zero, simpleReflCosetResidueLift_residue]
  exact hx

end LiftProperties

private lemma simpleReflCosetFinite_index_lt {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    i < (⟨i.val + 1, hi⟩ : Fin n) :=
  Nat.lt_succ_self i.val

/-- Distinctness `i ≠ ⟨i.val + 1, hi⟩` between adjacent indices in `Fin n`. -/
theorem simpleReflCosetFinite_index_ne {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    i ≠ (⟨i.val + 1, hi⟩ : Fin n) :=
  ne_of_lt (simpleReflCosetFinite_index_lt i hi)

/-- Upper-unitriangular elementary representative
`1 + (simpleReflCosetResidueLift F x : F) E_{i, i+1}` in `GL_n(F)` indexing left `I_n(F)`-cosets
inside `I_n(F) \dot{s}_i I_n(F)`. -/
noncomputable def simpleReflCosetFiniteUpper (F : Type*) [Field F] [ValuativeRel F]
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (x : 𝓀[F]) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  TauCeti.transvectionUnit (simpleReflCosetFinite_index_ne i hi)
    (simpleReflCosetResidueLift F x : F)

section FiniteReflCosets

variable (F : Type*) [Field F] [ValuativeRel F]

/-- Underlying matrix of `simpleReflCosetFiniteUpper F i hi x` as `1 + E_{i, i+1}(lift x)`. -/
@[simp]
theorem coe_simpleReflCosetFiniteUpper {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (x : 𝓀[F]) :
    ((simpleReflCosetFiniteUpper F i hi x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      1 + Matrix.single i ⟨i.val + 1, hi⟩ (simpleReflCosetResidueLift F x : F) := by
  unfold simpleReflCosetFiniteUpper
  exact TauCeti.coe_transvectionUnit_eq_one_add_single
    (simpleReflCosetFinite_index_ne i hi) (simpleReflCosetResidueLift F x : F)

/-- Scalar-multiple form `1 + (simpleReflCosetResidueLift F x : F) • E_{i, i+1}` of
`simpleReflCosetFiniteUpper F i hi x`. -/
theorem coe_simpleReflCosetFiniteUpper_smul {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (x : 𝓀[F]) :
    ((simpleReflCosetFiniteUpper F i hi x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      1 + (simpleReflCosetResidueLift F x : F) •
        Matrix.single i ⟨i.val + 1, hi⟩ (1 : F) := by
  rw [coe_simpleReflCosetFiniteUpper]
  congr 1
  ext a b
  simp [Matrix.single_apply]

/-- Normalization `simpleReflCosetFiniteUpper F i hi 0 = 1`. -/
@[simp]
theorem simpleReflCosetFiniteUpper_zero {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    simpleReflCosetFiniteUpper F i hi 0 = 1 := by
  unfold simpleReflCosetFiniteUpper
  rw [simpleReflCosetResidueLift_zero, ZeroMemClass.coe_zero, TauCeti.transvectionUnit_zero]

/-- Distinct residue classes define distinct upper transvection representatives. -/
theorem simpleReflCosetFiniteUpper_injective {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    Function.Injective (simpleReflCosetFiniteUpper F i hi) := by
  intro x₁ x₂ heq
  unfold simpleReflCosetFiniteUpper at heq
  have hval := TauCeti.transvectionUnit_injective (simpleReflCosetFinite_index_ne i hi) heq
  exact simpleReflCosetResidueLift_injective F (Subtype.ext hval)

private lemma transvectionUnit_coe_mem_iwahoriSubgroup {n : ℕ} {a b : Fin n} (hab : a < b)
    (c : 𝒪[F]) :
    TauCeti.transvectionUnit (ne_of_lt hab) (c : F) ∈ iwahoriSubgroup F n := by
  let u₀ : GL (Fin n) 𝒪[F] := TauCeti.transvectionUnit (ne_of_lt hab) c
  have hu₀_mem : u₀ ∈ iwahoriIntSubgroup F n := by
    rw [mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
    intro r k hkr
    rw [coe_residueGLHom_apply]
    have hneq_rk : r ≠ k := ne_of_gt hkr
    have hnot_ab : ¬ (a = r ∧ b = k) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hab hkr
    have hu_entry : u₀.1 r k = 0 := by
      dsimp [u₀]
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
        Matrix.one_apply_ne hneq_rk, zero_add, Matrix.single_apply]
      simp [hnot_ab]
    rw [hu_entry, map_zero]
  rw [← integralGLHom_transvectionUnit (ne_of_lt hab) c, integralGLHom_mem_iwahoriSubgroup_iff]
  exact hu₀_mem

/-- Every upper transvection representative `simpleReflCosetFiniteUpper F i hi x` lies in
`iwahoriSubgroup F n`. -/
theorem simpleReflCosetFiniteUpper_mem_iwahoriSubgroup {n : ℕ} (i : Fin n)
    (hi : i.val + 1 < n) (x : 𝓀[F]) :
    simpleReflCosetFiniteUpper F i hi x ∈ iwahoriSubgroup F n :=
  transvectionUnit_coe_mem_iwahoriSubgroup F (simpleReflCosetFinite_index_lt i hi)
    (simpleReflCosetResidueLift F x)

/-- Every product `simpleReflCosetFiniteUpper F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) * h`
with `h ∈ iwahoriSubgroup F n` belongs to `iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi)`. -/
theorem simpleReflCosetFinite_mem_iwahoriDoubleCosetSet (ϖ : Fˣ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (x : 𝓀[F]) {h : GL (Fin n) F}
    (hh : h ∈ iwahoriSubgroup F n) :
    simpleReflCosetFiniteUpper F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) * h ∈
      iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi) :=
  ⟨simpleReflCosetFiniteUpper F i hi x,
    simpleReflCosetFiniteUpper_mem_iwahoriSubgroup F i hi x, h, hh, rfl⟩

private lemma adjacent_swap_lt_of_lt_of_ne {n : ℕ} {i r k : Fin n} (hi : i.val + 1 < n)
    (hkr : k < r) (hne : ¬ (r = ⟨i.val + 1, hi⟩ ∧ k = i)) :
    Equiv.swap i ⟨i.val + 1, hi⟩ k < Equiv.swap i ⟨i.val + 1, hi⟩ r := by
  let j₀ : Fin n := ⟨i.val + 1, hi⟩
  change Equiv.swap i j₀ k < Equiv.swap i j₀ r
  by_cases hri : r = i
  · rw [hri, Equiv.swap_apply_left]
    have hklt_i : k < i := by rwa [← hri]
    have hkj : k ≠ j₀ := ne_of_lt (lt_trans hklt_i (simpleReflCosetFinite_index_lt i hi))
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hklt_i) hkj]
    exact lt_trans hklt_i (simpleReflCosetFinite_index_lt i hi)
  · by_cases hrj : r = j₀
    · rw [hrj, Equiv.swap_apply_right]
      have hki : k ≠ i := fun hk ↦ hne ⟨hrj, hk⟩
      have hklt_j : k < j₀ := by rwa [← hrj]
      rw [Equiv.swap_apply_of_ne_of_ne hki (ne_of_lt hklt_j), Fin.lt_def]
      have hkval_ne : k.val ≠ i.val := fun hv ↦ hki (Fin.ext hv)
      change k.val < i.val + 1 at hklt_j
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
      by_cases hki : k = i
      · rw [hki, Equiv.swap_apply_left, Fin.lt_def]
        have hrval_ne : r.val ≠ i.val + 1 := fun hv ↦ hrj (Fin.ext hv)
        have hiltr : i < r := by rwa [← hki]
        change i.val < r.val at hiltr
        dsimp [j₀]
        omega
      · by_cases hkj : k = j₀
        · rw [hkj, Equiv.swap_apply_right]
          have hjlt_r : j₀ < r := by rwa [← hkj]
          exact lt_trans (simpleReflCosetFinite_index_lt i hi) hjlt_r
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          exact hkr

/-- Left-coset parameter uniqueness for `simpleFiniteRefl i hi` under any residue section. -/
theorem simpleReflCosetFinite_eq_of_mul_eq (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (lift : 𝓀[F] → 𝒪[F]) (hlift : ∀ x : 𝓀[F], IsLocalRing.residue 𝒪[F] (lift x) = x)
    {x₁ x₂ : 𝓀[F]} {h₁ h₂ : GL (Fin n) F}
    (hh₁ : h₁ ∈ iwahoriSubgroup F n) (hh₂ : h₂ ∈ iwahoriSubgroup F n)
    (heq : TauCeti.transvectionUnit (simpleReflCosetFinite_index_ne i hi) (lift x₁ : F) *
        monomialGL ϖ (simpleFiniteRefl i hi) * h₁ =
      TauCeti.transvectionUnit (simpleReflCosetFinite_index_ne i hi) (lift x₂ : F) *
        monomialGL ϖ (simpleFiniteRefl i hi) * h₂) :
    x₁ = x₂ := by
  let j₀ : Fin n := ⟨i.val + 1, hi⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j₀
  have hij₀ : i ≠ j₀ := simpleReflCosetFinite_index_ne i hi
  have hconj_eq :
      (monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
          ((TauCeti.transvectionUnit hij₀ (lift x₁ : F))⁻¹ *
            TauCeti.transvectionUnit hij₀ (lift x₂ : F)) *
          monomialGL ϖ (simpleFiniteRefl i hi) = h₁ * h₂⁻¹ := by
    calc
      (monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
          ((TauCeti.transvectionUnit hij₀ (lift x₁ : F))⁻¹ *
            TauCeti.transvectionUnit hij₀ (lift x₂ : F)) *
          monomialGL ϖ (simpleFiniteRefl i hi)
        = (monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
            (TauCeti.transvectionUnit hij₀ (lift x₁ : F))⁻¹ *
            (TauCeti.transvectionUnit hij₀ (lift x₂ : F) *
              monomialGL ϖ (simpleFiniteRefl i hi) * h₂) * h₂⁻¹ := by group
      _ = (monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
            (TauCeti.transvectionUnit hij₀ (lift x₁ : F))⁻¹ *
            (TauCeti.transvectionUnit hij₀ (lift x₁ : F) *
              monomialGL ϖ (simpleFiniteRefl i hi) * h₁) * h₂⁻¹ := by rw [← heq]
      _ = h₁ * h₂⁻¹ := by group
  obtain ⟨d₀, hd₀, hd₀_eq⟩ :=
    mem_iwahoriSubgroup_iff_exists.mp
      ((iwahoriSubgroup F n).mul_mem hh₁ ((iwahoriSubgroup F n).inv_mem hh₂))
  have htrans_prod :
      (TauCeti.transvectionUnit hij₀ (lift x₁ : F))⁻¹ *
          TauCeti.transvectionUnit hij₀ (lift x₂ : F) =
        TauCeti.transvectionUnit hij₀ ((-(lift x₁) + lift x₂ : 𝒪[F]) : F) := by
    rw [TauCeti.transvectionUnit_inv, ← TauCeti.transvectionUnit_add]
    simp
  rw [htrans_prod, monomialGL_simpleFiniteRefl_eq_permutationGL,
    TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL] at hconj_eq
  have hentry_ji : (d₀.1 j₀ i : F) = ((-(lift x₁) + lift x₂ : 𝒪[F]) : F) := by
    rw [← coe_integralGLHom_apply d₀ j₀ i, hd₀_eq, ← hconj_eq]
    have hswap_i : σ.symm i = j₀ := by simp [σ]
    have hswap_j : σ.symm j₀ = i := by simp [σ]
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
      Matrix.one_apply_ne hij₀.symm, zero_add, Matrix.single_apply, hswap_i, hswap_j]
    simp
  have hmem_max : -(lift x₁) + lift x₂ ∈ 𝓂[F] := by
    rw [← Subtype.ext hentry_ji]
    exact iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int hd₀
      (simpleReflCosetFinite_index_lt i hi)
  have hres_zero : IsLocalRing.residue 𝒪[F] (-(lift x₁) + lift x₂) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr hmem_max
  rw [map_add, map_neg, hlift x₁, hlift x₂] at hres_zero
  exact neg_add_eq_zero.mp hres_zero

/-- **Rank-1 left-coset decomposition for simple finite reflections** (general residue section):
for any section `lift : 𝓀[F] → 𝒪[F]` of `IsLocalRing.residue 𝒪[F]`, every element
`g ∈ iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi)` admits a unique `x : 𝓀[F]` such that
`g = (1 + (lift x : F) E_{i, i+1}) * monomialGL ϖ (simpleFiniteRefl i hi) * h` for some
`h ∈ iwahoriSubgroup F n`. -/
theorem simpleReflCosetFinite_existsUnique_of_section (ϖ : Fˣ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (lift : 𝓀[F] → 𝒪[F])
    (hlift : ∀ x : 𝓀[F], IsLocalRing.residue 𝒪[F] (lift x) = x)
    {g : GL (Fin n) F} (hg : g ∈ iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi)) :
    ∃! x : 𝓀[F], ∃ h ∈ iwahoriSubgroup F n,
      g = TauCeti.transvectionUnit (simpleReflCosetFinite_index_ne i hi) (lift x : F) *
        monomialGL ϖ (simpleFiniteRefl i hi) * h := by
  let j₀ : Fin n := ⟨i.val + 1, hi⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j₀
  have hij₀ : i ≠ j₀ := simpleReflCosetFinite_index_ne i hi
  have hlt_ij₀ : i < j₀ := simpleReflCosetFinite_index_lt i hi
  rcases (mem_iwahoriDoubleCosetSet_iff ϖ).mp hg with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  obtain ⟨b₁₀, hb₁₀, rfl⟩ := mem_iwahoriSubgroup_iff_exists.mp hb₁
  have hres_ne : IsLocalRing.residue 𝒪[F] (b₁₀.1 j₀ j₀) ≠ 0 :=
    isUnit_iff_residue_ne_zero.mp (iwahoriDoubleCoset_isUnit_diag_of_mem_int hb₁₀ j₀)
  let x₀ : 𝓀[F] :=
    IsLocalRing.residue 𝒪[F] (b₁₀.1 i j₀) * (IsLocalRing.residue 𝒪[F] (b₁₀.1 j₀ j₀))⁻¹
  let u₀ : GL (Fin n) 𝒪[F] := TauCeti.transvectionUnit hij₀ (lift x₀)
  let p₀ : GL (Fin n) 𝒪[F] := TauCeti.permutationGL (k := 𝒪[F]) σ
  let m₀ : GL (Fin n) 𝒪[F] := p₀⁻¹ * (u₀⁻¹ * b₁₀) * p₀
  have hm₀_mem : m₀ ∈ iwahoriIntSubgroup F n := by
    rw [mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
    intro r k hkr
    rw [coe_residueGLHom_apply,
      TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply σ (u₀⁻¹ * b₁₀) r k,
      transvectionUnit_inv_mul_apply hij₀ (lift x₀) b₁₀ (σ r) (σ k)]
    by_cases hrk_pair : r = j₀ ∧ k = i
    · rcases hrk_pair with ⟨hr, hk⟩
      have hσr : σ r = i := by rw [hr, Equiv.swap_apply_right]
      have hσk : σ k = j₀ := by rw [hk, Equiv.swap_apply_left]
      rw [hσr, hσk]
      simp only [↓reduceIte, map_sub, map_mul, hlift x₀]
      dsimp [x₀]
      rw [mul_assoc, inv_mul_cancel₀ hres_ne, mul_one, sub_self]
    · have hσlt : σ k < σ r := adjacent_swap_lt_of_lt_of_ne hi hkr hrk_pair
      by_cases hσri : σ r = i
      · simp only [hσri, ↓reduceIte, map_sub, map_mul]
        have hσki : σ k < i := by rwa [← hσri]
        rw [(IsLocalRing.residue_eq_zero_iff _).mpr
              (iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int hb₁₀ hσki),
            (IsLocalRing.residue_eq_zero_iff _).mpr
              (iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int hb₁₀
                (lt_trans hσki hlt_ij₀)),
            mul_zero, sub_zero]
      · simp only [hσri, ↓reduceIte, sub_zero]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr
          (iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int hb₁₀ hσlt)
  have hm_iwahori : integralGLHom F n m₀ ∈ iwahoriSubgroup F n :=
    (integralGLHom_mem_iwahoriSubgroup_iff F m₀).mpr hm₀_mem
  have hx₀_eq :
      integralGLHom F n b₁₀ * monomialGL ϖ (simpleFiniteRefl i hi) * b₂ =
        TauCeti.transvectionUnit (simpleReflCosetFinite_index_ne i hi) (lift x₀ : F) *
          monomialGL ϖ (simpleFiniteRefl i hi) * (integralGLHom F n m₀ * b₂) := by
    have hm_map : integralGLHom F n m₀ =
        (monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
          ((TauCeti.transvectionUnit (simpleReflCosetFinite_index_ne i hi) (lift x₀ : F))⁻¹ *
            integralGLHom F n b₁₀) *
          monomialGL ϖ (simpleFiniteRefl i hi) := by
      dsimp [m₀, u₀, p₀]
      rw [map_mul, map_mul, map_inv, map_mul, map_inv, integralGLHom_transvectionUnit,
        integralGLHom_permutationGL, monomialGL_simpleFiniteRefl_eq_permutationGL]
    rw [hm_map]
    group
  have hh₀ : integralGLHom F n m₀ * b₂ ∈ iwahoriSubgroup F n :=
    (iwahoriSubgroup F n).mul_mem hm_iwahori hb₂
  refine ⟨x₀, ⟨integralGLHom F n m₀ * b₂, hh₀, hx₀_eq⟩, ?_⟩
  rintro y ⟨h, hh, hy⟩
  exact (simpleReflCosetFinite_eq_of_mul_eq F ϖ i hi lift hlift hh₀ hh (hx₀_eq.symm.trans hy)).symm

/-- **Rank-1 left-coset decomposition for simple finite reflections**: every element
`g ∈ iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi)` factors as
`simpleReflCosetFiniteUpper F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) * h` for a unique
`x : 𝓀[F]` and some `h ∈ iwahoriSubgroup F n`. -/
theorem simpleReflCosetFinite_existsUnique (ϖ : Fˣ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) {g : GL (Fin n) F}
    (hg : g ∈ iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi)) :
    ∃! x : 𝓀[F], ∃ h ∈ iwahoriSubgroup F n,
      g = simpleReflCosetFiniteUpper F i hi x *
        monomialGL ϖ (simpleFiniteRefl i hi) * h := by
  simpa only [simpleReflCosetFiniteUpper] using
    simpleReflCosetFinite_existsUnique_of_section F ϖ i hi
      (simpleReflCosetResidueLift F) (simpleReflCosetResidueLift_residue F) hg

/-- Decomposition of `iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi)` into left cosets of
`iwahoriSubgroup F n` indexed by `x : 𝓀[F]`. -/
theorem iwahoriDoubleCosetSet_simpleFiniteRefl_eq_iUnion (ϖ : Fˣ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) :
    iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi) =
      ⋃ x : 𝓀[F],
        (simpleReflCosetFiniteUpper F i hi x * monomialGL ϖ (simpleFiniteRefl i hi)) •
          (iwahoriSubgroup F n : Set (GL (Fin n) F)) := by
  ext g
  rw [Set.mem_iUnion]
  constructor
  · intro hg
    obtain ⟨x, ⟨h, hh, rfl⟩, _⟩ := simpleReflCosetFinite_existsUnique F ϖ i hi hg
    exact ⟨x, h, hh, rfl⟩
  · rintro ⟨x, h, hh, rfl⟩
    exact simpleReflCosetFinite_mem_iwahoriDoubleCosetSet F ϖ i hi x hh

/-- Canonical bijection `k_F ≃ I_n(F) \dot{s}_i I_n(F) / I_n(F)` between the residue field and the
left `iwahoriSubgroup`-cosets contained in `iwahoriDoubleCosetSet F ϖ (simpleFiniteRefl i hi)`. -/
noncomputable def simpleReflCosetFiniteQuotientEquiv (ϖ : Fˣ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) :
    𝓀[F] ≃ iwahoriDoubleCosetLeftQuotient F ϖ (simpleFiniteRefl i hi) := by
  refine Equiv.ofBijective
    (fun x : 𝓀[F] ↦
      ⟨QuotientGroup.mk
          (simpleReflCosetFiniteUpper F i hi x * monomialGL ϖ (simpleFiniteRefl i hi)),
        (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mpr
          (by
            simpa using simpleReflCosetFinite_mem_iwahoriDoubleCosetSet F ϖ i hi x
              (iwahoriSubgroup F n).one_mem)⟩)
    ⟨?_, ?_⟩
  · intro x₁ x₂ heq
    have hrel :
        (simpleReflCosetFiniteUpper F i hi x₁ * monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
            (simpleReflCosetFiniteUpper F i hi x₂ * monomialGL ϖ (simpleFiniteRefl i hi)) ∈
          iwahoriSubgroup F n :=
      QuotientGroup.eq.mp (congrArg Subtype.val heq)
    have hprod :
        simpleReflCosetFiniteUpper F i hi x₁ * monomialGL ϖ (simpleFiniteRefl i hi) *
            ((simpleReflCosetFiniteUpper F i hi x₁ * monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
              (simpleReflCosetFiniteUpper F i hi x₂ * monomialGL ϖ (simpleFiniteRefl i hi))) =
          simpleReflCosetFiniteUpper F i hi x₂ * monomialGL ϖ (simpleFiniteRefl i hi) * 1 := by
      group
    exact simpleReflCosetFinite_eq_of_mul_eq F ϖ i hi (simpleReflCosetResidueLift F)
      (simpleReflCosetResidueLift_residue F) hrel (iwahoriSubgroup F n).one_mem hprod
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨x, ⟨h, hh, rfl⟩, _⟩ :=
        simpleReflCosetFinite_existsUnique F ϖ i hi
          ((mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq)
      refine ⟨x, Subtype.ext ?_⟩
      rw [QuotientGroup.eq]
      have hcancel :
          (simpleReflCosetFiniteUpper F i hi x * monomialGL ϖ (simpleFiniteRefl i hi))⁻¹ *
              (simpleReflCosetFiniteUpper F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) * h) =
            h := by group
      rwa [hcancel]

/-- The cardinal `Nat.card` of left `I_n(F)`-cosets in `I_n(F) \dot{s}_i I_n(F)` equals
`Nat.card 𝓀[F]`. -/
theorem simpleReflCosetFinite_natCard_leftQuotient (ϖ : Fˣ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) :
    Nat.card (iwahoriDoubleCosetLeftQuotient F ϖ (simpleFiniteRefl i hi)) = Nat.card 𝓀[F] :=
  (Nat.card_congr (simpleReflCosetFiniteQuotientEquiv F ϖ i hi)).symm

end FiniteReflCosets

end ResidueLiftAndFiniteRefl

/-! ### 5. Explicit Rank-1 Left-Coset Decomposition for the Lowest-Alcove Affine Reflection -/

section AffineReflCosets

private lemma simpleReflCosetAffine_zero_lt_last (n : ℕ) (hn : 2 ≤ n) :
    (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by
  rw [Fin.lt_def]
  dsimp
  omega

/-- Distinctness `⟨n - 1, _⟩ ≠ ⟨0, _⟩` in `Fin n` for `2 ≤ n`. -/
theorem simpleReflCosetAffine_index_ne (n : ℕ) (hn : 2 ≤ n) :
    (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
  ne_of_gt (simpleReflCosetAffine_zero_lt_last n hn)

/-- Lower-unitriangular elementary representative
`1 + (simpleReflCosetResidueLift F x : F) * (ϖ : F) E_{n-1, 0}` in `GL_n(F)` indexing left
`I_n(F)`-cosets inside `I_n(F) \dot{s}_{\mathrm{aff}} I_n(F)` for `2 ≤ n`. -/
noncomputable def simpleReflCosetAffineLower (F : Type*) [Field F] [ValuativeRel F]
    (ϖ : Fˣ) (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F]) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
    ((simpleReflCosetResidueLift F x : F) * (ϖ : F))

section GeneralAffineLowerAPI

variable (F : Type*) [Field F] [ValuativeRel F]

/-- Underlying matrix of `simpleReflCosetAffineLower F ϖ n hn x` as
`1 + E_{n-1, 0}((lift x) * ϖ)`. -/
@[simp]
theorem coe_simpleReflCosetAffineLower (ϖ : Fˣ) (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F]) :
    ((simpleReflCosetAffineLower F ϖ n hn x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      1 + Matrix.single ⟨n - 1, by omega⟩ ⟨0, by omega⟩
        ((simpleReflCosetResidueLift F x : F) * (ϖ : F)) := by
  unfold simpleReflCosetAffineLower
  exact TauCeti.coe_transvectionUnit_eq_one_add_single
    (simpleReflCosetAffine_index_ne n hn) ((simpleReflCosetResidueLift F x : F) * (ϖ : F))

/-- Scalar-multiple form `1 + ((simpleReflCosetResidueLift F x : F) * (ϖ : F)) • E_{n-1, 0}` of
`simpleReflCosetAffineLower F ϖ n hn x`. -/
theorem coe_simpleReflCosetAffineLower_smul (ϖ : Fˣ) (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F]) :
    ((simpleReflCosetAffineLower F ϖ n hn x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      1 + ((simpleReflCosetResidueLift F x : F) * (ϖ : F)) •
        Matrix.single ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (1 : F) := by
  rw [coe_simpleReflCosetAffineLower]
  congr 1
  ext a b
  simp [Matrix.single_apply]

/-- Normalization `simpleReflCosetAffineLower F ϖ n hn 0 = 1`. -/
@[simp]
theorem simpleReflCosetAffineLower_zero (ϖ : Fˣ) (n : ℕ) (hn : 2 ≤ n) :
    simpleReflCosetAffineLower F ϖ n hn 0 = 1 := by
  unfold simpleReflCosetAffineLower
  rw [simpleReflCosetResidueLift_zero, ZeroMemClass.coe_zero, zero_mul,
    TauCeti.transvectionUnit_zero]

/-- Distinct residue classes define distinct affine lower transvection representatives. -/
theorem simpleReflCosetAffineLower_injective (ϖ : Fˣ) (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (simpleReflCosetAffineLower F ϖ n hn) := by
  intro x₁ x₂ heq
  unfold simpleReflCosetAffineLower at heq
  have hmul := TauCeti.transvectionUnit_injective (simpleReflCosetAffine_index_ne n hn) heq
  exact simpleReflCosetResidueLift_injective F
    (Subtype.ext (mul_right_cancel₀ (Units.ne_zero ϖ) hmul))

end GeneralAffineLowerAPI

section AffineReflDVR

variable {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]

private lemma irreducible_mem_maximalIdeal {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) :
    ϖ₀ ∈ 𝓂[F] := by
  by_contra hnot
  exact hϖ₀.not_isUnit (IsLocalRing.notMem_maximalIdeal.mp hnot)

private lemma exists_mul_of_mem_maximalIdeal {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀)
    {y : 𝒪[F]} (hy : y ∈ 𝓂[F]) :
    ∃ z : 𝒪[F], y = ϖ₀ * z := by
  rw [hϖ₀.maximalIdeal_eq, Ideal.mem_span_singleton] at hy
  exact hy

private lemma transvectionUnit_mul_irreducible_mem_iwahoriSubgroup
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) (c : 𝒪[F]) :
    TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
      ((c : F) * (ϖ : F)) ∈ iwahoriSubgroup F n := by
  let v₀ : GL (Fin n) 𝒪[F] :=
    TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn) (c * ϖ₀)
  have hϖ₀_res : IsLocalRing.residue 𝒪[F] ϖ₀ = 0 :=
    (IsLocalRing.residue_eq_zero_iff ϖ₀).mpr (irreducible_mem_maximalIdeal hϖ₀)
  have hv₀_mem : v₀ ∈ iwahoriIntSubgroup F n := by
    rw [mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
    intro r k hkr
    rw [coe_residueGLHom_apply]
    have hneq_rk : r ≠ k := ne_of_gt hkr
    have hv_entry : v₀.1 r k =
        (Matrix.single ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (c * ϖ₀) :
          Matrix (Fin n) (Fin n) 𝒪[F]) r k := by
      dsimp [v₀]
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
        Matrix.one_apply_ne hneq_rk, zero_add]
    rw [hv_entry, Matrix.single_apply]
    split_ifs
    · rw [map_mul, hϖ₀_res, mul_zero]
    · exact map_zero (IsLocalRing.residue 𝒪[F])
  have hmap : integralGLHom F n v₀ =
      TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn) ((c : F) * (ϖ : F)) := by
    dsimp [v₀]
    rw [integralGLHom_transvectionUnit, MulMemClass.coe_mul, hϖ]
  rw [← hmap, integralGLHom_mem_iwahoriSubgroup_iff]
  exact hv₀_mem

/-- Over a discrete valuation ring where `ϖ` lifts to an irreducible element `ϖ₀ : 𝒪[F]`, every
`simpleReflCosetAffineLower F ϖ n hn x` belongs to `iwahoriSubgroup F n`. -/
theorem simpleReflCosetAffineLower_mem_iwahoriSubgroup_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F]) :
    simpleReflCosetAffineLower F ϖ n hn x ∈ iwahoriSubgroup F n :=
  transvectionUnit_mul_irreducible_mem_iwahoriSubgroup hϖ₀ hϖ n hn
    (simpleReflCosetResidueLift F x)

/-- Over a discrete valuation ring, every product
`simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn) * h` with
`h ∈ iwahoriSubgroup F n` belongs to `iwahoriDoubleCosetSet F ϖ (affineRefl n hn)`. -/
theorem simpleReflCosetAffine_mem_iwahoriDoubleCosetSet_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F]) {h : GL (Fin n) F} (hh : h ∈ iwahoriSubgroup F n) :
    simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn) * h ∈
      iwahoriDoubleCosetSet F ϖ (affineRefl n hn) :=
  ⟨simpleReflCosetAffineLower F ϖ n hn x,
    simpleReflCosetAffineLower_mem_iwahoriSubgroup_of_irreducible hϖ₀ hϖ n hn x, h, hh, rfl⟩

/-- Left-coset parameter uniqueness for `affineRefl n hn` over a discrete valuation ring. -/
theorem simpleReflCosetAffine_eq_of_mul_eq_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) (lift : 𝓀[F] → 𝒪[F])
    (hlift : ∀ x : 𝓀[F], IsLocalRing.residue 𝒪[F] (lift x) = x)
    {x₁ x₂ : 𝓀[F]} {h₁ h₂ : GL (Fin n) F}
    (hh₁ : h₁ ∈ iwahoriSubgroup F n) (hh₂ : h₂ ∈ iwahoriSubgroup F n)
    (heq : TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
          ((lift x₁ : F) * (ϖ : F)) * monomialGL ϖ (affineRefl n hn) * h₁ =
        TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
          ((lift x₂ : F) * (ϖ : F)) * monomialGL ϖ (affineRefl n hn) * h₂) :
    x₁ = x₂ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hzn0 : zn ≠ z0 := simpleReflCosetAffine_index_ne n hn
  have hconj_eq :
      (monomialGL ϖ (affineRefl n hn))⁻¹ *
          ((TauCeti.transvectionUnit hzn0 ((lift x₁ : F) * (ϖ : F)))⁻¹ *
            TauCeti.transvectionUnit hzn0 ((lift x₂ : F) * (ϖ : F))) *
          monomialGL ϖ (affineRefl n hn) = h₁ * h₂⁻¹ := by
    calc
      (monomialGL ϖ (affineRefl n hn))⁻¹ *
          ((TauCeti.transvectionUnit hzn0 ((lift x₁ : F) * (ϖ : F)))⁻¹ *
            TauCeti.transvectionUnit hzn0 ((lift x₂ : F) * (ϖ : F))) *
          monomialGL ϖ (affineRefl n hn)
        = (monomialGL ϖ (affineRefl n hn))⁻¹ *
            (TauCeti.transvectionUnit hzn0 ((lift x₁ : F) * (ϖ : F)))⁻¹ *
            (TauCeti.transvectionUnit hzn0 ((lift x₂ : F) * (ϖ : F)) *
              monomialGL ϖ (affineRefl n hn) * h₂) * h₂⁻¹ := by group
      _ = (monomialGL ϖ (affineRefl n hn))⁻¹ *
            (TauCeti.transvectionUnit hzn0 ((lift x₁ : F) * (ϖ : F)))⁻¹ *
            (TauCeti.transvectionUnit hzn0 ((lift x₁ : F) * (ϖ : F)) *
              monomialGL ϖ (affineRefl n hn) * h₁) * h₂⁻¹ := by rw [← heq]
      _ = h₁ * h₂⁻¹ := by group
  obtain ⟨d₀, _, hd₀_eq⟩ :=
    mem_iwahoriSubgroup_iff_exists.mp
      ((iwahoriSubgroup F n).mul_mem hh₁ ((iwahoriSubgroup F n).inv_mem hh₂))
  have htrans_prod :
      (TauCeti.transvectionUnit hzn0 ((lift x₁ : F) * (ϖ : F)))⁻¹ *
          TauCeti.transvectionUnit hzn0 ((lift x₂ : F) * (ϖ : F)) =
        TauCeti.transvectionUnit hzn0 (((-(lift x₁) + lift x₂ : 𝒪[F]) : F) * (ϖ : F)) := by
    rw [TauCeti.transvectionUnit_inv, ← TauCeti.transvectionUnit_add]
    congr 1
    push_cast
    ring
  have hcow_z0 : (affineRefl n hn).coweight z0 = -1 := by
    rw [affineRefl_coweight_apply]
    simp [z0]
  have hentry_z0_zn :
      (d₀.1 z0 zn : F) = ((-(lift x₁) + lift x₂ : 𝒪[F]) : F) * (ϖ : F)⁻¹ := by
    rw [← coe_integralGLHom_apply d₀ z0 zn, hd₀_eq, ← hconj_eq, htrans_prod,
      monomialGL_affineRefl_conj_apply]
    change (ϖ : F) ^ ((affineRefl n hn).coweight z0) *
        ((TauCeti.transvectionUnit hzn0
          (((-(lift x₁) + lift x₂ : 𝒪[F]) : F) * (ϖ : F)) : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F)
          (Equiv.swap z0 zn z0) (Equiv.swap z0 zn zn) *
        (ϖ : F) ^ ((affineRefl n hn).coweight (Equiv.swap z0 zn zn)) = _
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hcow_z0, _root_.zpow_neg_one,
      TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
      Matrix.one_apply_ne hzn0, zero_add, Matrix.single_apply]
    simp only [and_self, ↓reduceIte]
    calc
      (ϖ : F)⁻¹ * (((-(lift x₁) + lift x₂ : 𝒪[F]) : F) * (ϖ : F)) * (ϖ : F)⁻¹
        = ((-(lift x₁) + lift x₂ : 𝒪[F]) : F) * ((ϖ : F) * (ϖ : F)⁻¹) * (ϖ : F)⁻¹ := by ring
      _ = ((-(lift x₁) + lift x₂ : 𝒪[F]) : F) * (ϖ : F)⁻¹ := by
          rw [mul_inv_cancel₀ (Units.ne_zero ϖ), mul_one]
  have hmul_ϖ : ((d₀.1 z0 zn * ϖ₀ : 𝒪[F]) : F) = ((-(lift x₁) + lift x₂ : 𝒪[F]) : F) := by
    rw [MulMemClass.coe_mul, hentry_z0_zn, hϖ, mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero ϖ), mul_one]
  have hint_eq : -(lift x₁) + lift x₂ = d₀.1 z0 zn * ϖ₀ := (Subtype.ext hmul_ϖ).symm
  have hϖ₀_res : IsLocalRing.residue 𝒪[F] ϖ₀ = 0 :=
    (IsLocalRing.residue_eq_zero_iff ϖ₀).mpr (irreducible_mem_maximalIdeal hϖ₀)
  have hres : IsLocalRing.residue 𝒪[F] (-(lift x₁) + lift x₂) = 0 := by
    rw [hint_eq, map_mul, hϖ₀_res, mul_zero]
  rw [map_add, map_neg, hlift x₁, hlift x₂] at hres
  exact neg_add_eq_zero.mp hres

/-- **Rank-1 left-coset decomposition for the lowest-alcove affine reflection** over a discrete
valuation ring (general residue section): for `2 ≤ n` and any section `lift : 𝓀[F] → 𝒪[F]` of
`IsLocalRing.residue 𝒪[F]`, every `g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)` writes as
`(1 + (lift x : F) * (ϖ : F) E_{n-1, 0}) * monomialGL ϖ (affineRefl n hn) * h` for a unique
`x : 𝓀[F]` and some `h ∈ iwahoriSubgroup F n`. -/
theorem simpleReflCosetAffine_existsUnique_of_section_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) (lift : 𝓀[F] → 𝒪[F])
    (hlift : ∀ x : 𝓀[F], IsLocalRing.residue 𝒪[F] (lift x) = x)
    {g : GL (Fin n) F} (hg : g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)) :
    ∃! x : 𝓀[F], ∃ h ∈ iwahoriSubgroup F n,
      g = TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
          ((lift x : F) * (ϖ : F)) * monomialGL ϖ (affineRefl n hn) * h := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap z0 zn
  have hzn0 : zn ≠ z0 := simpleReflCosetAffine_index_ne n hn
  have hz0lt_zn : z0 < zn := simpleReflCosetAffine_zero_lt_last n hn
  have hϖ_ne : (ϖ : F) ≠ 0 := Units.ne_zero ϖ
  have hϖ₀_mem : ϖ₀ ∈ 𝓂[F] := irreducible_mem_maximalIdeal hϖ₀
  rcases (mem_iwahoriDoubleCosetSet_iff ϖ).mp hg with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  obtain ⟨b₁₀, hb₁₀, rfl⟩ := mem_iwahoriSubgroup_iff_exists.mp hb₁
  obtain ⟨m₀, hm₀_eq⟩ :=
    exists_mul_of_mem_maximalIdeal hϖ₀
      (iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int hb₁₀ hz0lt_zn)
  have hres_z0_ne : IsLocalRing.residue 𝒪[F] (b₁₀.1 z0 z0) ≠ 0 :=
    isUnit_iff_residue_ne_zero.mp (iwahoriDoubleCoset_isUnit_diag_of_mem_int hb₁₀ z0)
  let x₀ : 𝓀[F] :=
    IsLocalRing.residue 𝒪[F] m₀ * (IsLocalRing.residue 𝒪[F] (b₁₀.1 z0 z0))⁻¹
  have hdiff_mem : m₀ - lift x₀ * b₁₀.1 z0 z0 ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, hlift x₀]
    dsimp [x₀]
    rw [mul_assoc, inv_mul_cancel₀ hres_z0_ne, mul_one, sub_self]
  obtain ⟨t₀, ht₀_eq⟩ := exists_mul_of_mem_maximalIdeal hϖ₀ hdiff_mem
  let v₀ : GL (Fin n) 𝒪[F] := TauCeti.transvectionUnit hzn0 (lift x₀ * ϖ₀)
  let q₀ : GL (Fin n) 𝒪[F] := v₀⁻¹ * b₁₀
  have hq₀_apply : ∀ a b : Fin n,
      q₀.1 a b = b₁₀.1 a b - if a = zn then (lift x₀ * ϖ₀) * b₁₀.1 z0 b else 0 :=
    fun a b ↦ transvectionUnit_inv_mul_apply hzn0 (lift x₀ * ϖ₀) b₁₀ a b
  have hq₀_zn_z0 : q₀.1 zn z0 = ϖ₀ * (ϖ₀ * t₀) := by
    simp only [hq₀_apply, ↓reduceIte]
    rw [hm₀_eq]
    calc
      ϖ₀ * m₀ - lift x₀ * ϖ₀ * b₁₀.1 z0 z0 = ϖ₀ * (m₀ - lift x₀ * b₁₀.1 z0 z0) := by ring
      _ = ϖ₀ * (ϖ₀ * t₀) := by rw [ht₀_eq]
  have hq₀_subdiag : ∀ a b : Fin n, b < a → q₀.1 a b ∈ 𝓂[F] := by
    intro a b hba
    rw [hq₀_apply]
    have hba_mem := iwahoriDoubleCoset_subdiag_mem_maximalIdeal_of_mem_int hb₁₀ hba
    split_ifs
    · exact Ideal.sub_mem 𝓂[F] hba_mem
        (Ideal.mul_mem_right (b₁₀.1 z0 b) 𝓂[F] (Ideal.mul_mem_left 𝓂[F] (lift x₀) hϖ₀_mem))
    · simpa using hba_mem
  have hq₀_diag_unit : ∀ a : Fin n, IsUnit (q₀.1 a a) := by
    intro a
    rw [isUnit_iff_residue_ne_zero, hq₀_apply]
    have ha_ne := isUnit_iff_residue_ne_zero.mp
      (iwahoriDoubleCoset_isUnit_diag_of_mem_int hb₁₀ a)
    have hϖ₀_res : IsLocalRing.residue 𝒪[F] ϖ₀ = 0 :=
      (IsLocalRing.residue_eq_zero_iff ϖ₀).mpr hϖ₀_mem
    split_ifs
    · rw [map_sub, map_mul, map_mul, hϖ₀_res, mul_zero, zero_mul, sub_zero]
      exact ha_ne
    · simpa using ha_ne
  let h' : GL (Fin n) F :=
    (monomialGL ϖ (affineRefl n hn))⁻¹ * integralGLHom F n q₀ * monomialGL ϖ (affineRefl n hn)
  have hcow_z0 : (affineRefl n hn).coweight z0 = -1 := by
    rw [affineRefl_coweight_apply]
    simp [z0]
  have hcow_zn : (affineRefl n hn).coweight zn = 1 := by
    rw [affineRefl_coweight_apply]
    have hne0 : n - 1 ≠ 0 := by omega
    simp [zn, hne0]
  have hcow_mid : ∀ a : Fin n, a ≠ z0 → a ≠ zn → (affineRefl n hn).coweight a = 0 := by
    intro a haz0 hazn
    rw [affineRefl_coweight_apply]
    have ha0 : a.val ≠ 0 := fun hv ↦ haz0 (Fin.ext hv)
    have han : a.val ≠ n - 1 := fun hv ↦ hazn (Fin.ext hv)
    simp [ha0, han]
  have hh'_mem_int : ∀ r k : Fin n,
      ∃ y : 𝒪[F], (y : F) = h'.1 r k ∧ (k < r → y ∈ 𝓂[F]) ∧ (r = k → IsUnit y) := by
    intro r k
    have hh'_entry : h'.1 r k =
        (ϖ : F) ^ ((affineRefl n hn).coweight r) * (q₀.1 (σ r) (σ k) : F) *
          (ϖ : F) ^ ((affineRefl n hn).coweight (σ k)) := by
      change (((monomialGL ϖ (affineRefl n hn))⁻¹ * integralGLHom F n q₀ *
        monomialGL ϖ (affineRefl n hn) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) r k = _
      rw [monomialGL_affineRefl_conj_apply, coe_integralGLHom_apply]
    by_cases hrk_eq : r = k
    · subst hrk_eq
      have hsum_zero : (affineRefl n hn).coweight r + (affineRefl n hn).coweight (σ r) = 0 := by
        by_cases hrz0 : r = z0
        · rw [hrz0, Equiv.swap_apply_left, hcow_z0, hcow_zn]
          omega
        · by_cases hrzn : r = zn
          · rw [hrzn, Equiv.swap_apply_right, hcow_zn, hcow_z0]
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hrz0 hrzn, hcow_mid r hrz0 hrzn]
            omega
      refine ⟨q₀.1 (σ r) (σ r), ?_, fun hlt ↦ absurd hlt (lt_irrefl r),
        fun _ ↦ hq₀_diag_unit (σ r)⟩
      rw [hh'_entry]
      calc
        (q₀.1 (σ r) (σ r) : F)
          = (q₀.1 (σ r) (σ r) : F) *
              (ϖ : F) ^ ((affineRefl n hn).coweight r + (affineRefl n hn).coweight (σ r)) := by
              rw [hsum_zero, zpow_zero, mul_one]
        _ = (ϖ : F) ^ ((affineRefl n hn).coweight r) * (q₀.1 (σ r) (σ r) : F) *
              (ϖ : F) ^ ((affineRefl n hn).coweight (σ r)) := by
              rw [zpow_add₀ hϖ_ne]
              ring
    · by_cases hkr : k < r
      · have hr_ne_z0 : r ≠ z0 := by
          intro hr0
          rw [hr0] at hkr
          exact Nat.not_lt_zero k.val hkr
        have hk_ne_zn : k ≠ zn := by
          intro hkn
          rw [hkn, Fin.lt_def] at hkr
          have hrlt : r.val < n := r.isLt
          dsimp [zn] at hkr
          omega
        have hcr_nonneg : 0 ≤ (affineRefl n hn).coweight r := by
          by_cases hrzn : r = zn
          · rw [hrzn, hcow_zn]
            omega
          · rw [hcow_mid r hr_ne_z0 hrzn]
        have hck_nonneg : 0 ≤ (affineRefl n hn).coweight (σ k) := by
          by_cases hkz0 : k = z0
          · rw [hkz0, Equiv.swap_apply_left, hcow_zn]
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hkz0 hk_ne_zn, hcow_mid k hkz0 hk_ne_zn]
        let e : ℕ := ((affineRefl n hn).coweight r + (affineRefl n hn).coweight (σ k)).toNat
        have he_cast :
            (e : ℤ) = (affineRefl n hn).coweight r + (affineRefl n hn).coweight (σ k) :=
          Int.toNat_of_nonneg (add_nonneg hcr_nonneg hck_nonneg)
        refine ⟨q₀.1 (σ r) (σ k) * ϖ₀ ^ e, ?_, ?_, fun h ↦ absurd h hrk_eq⟩
        · rw [hh'_entry, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hϖ, ← zpow_natCast,
            he_cast, zpow_add₀ hϖ_ne]
          ring
        · intro _
          by_cases he0 : e = 0
          · have hsum0 : (affineRefl n hn).coweight r + (affineRefl n hn).coweight (σ k) = 0 := by
              rw [← he_cast, he0]
              rfl
            have hrzn : r ≠ zn := by
              intro hrn
              rw [hrn, hcow_zn] at hsum0
              omega
            have hkz0 : k ≠ z0 := by
              intro hk0
              rw [hk0, Equiv.swap_apply_left, hcow_zn] at hsum0
              omega
            rw [he0, pow_zero, mul_one, Equiv.swap_apply_of_ne_of_ne hr_ne_z0 hrzn,
              Equiv.swap_apply_of_ne_of_ne hkz0 hk_ne_zn]
            exact hq₀_subdiag r k hkr
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he0
            rw [hm, pow_succ']
            exact Ideal.mul_mem_left 𝓂[F] (q₀.1 (σ r) (σ k))
              (Ideal.mul_mem_right (ϖ₀ ^ m) 𝓂[F] hϖ₀_mem)
      · have hrk_lt : r < k := lt_of_le_of_ne (le_of_not_gt hkr) hrk_eq
        have hr_ne_zn : r ≠ zn := by
          intro hrn
          rw [hrn, Fin.lt_def] at hrk_lt
          have hklt : k.val < n := k.isLt
          dsimp [zn] at hrk_lt
          omega
        have hk_ne_z0 : k ≠ z0 := by
          intro hk0
          rw [hk0] at hrk_lt
          exact Nat.not_lt_zero r.val hrk_lt
        by_cases hrz0 : r = z0
        · by_cases hkzn : k = zn
          · refine ⟨t₀, ?_, fun hlt ↦ absurd hlt hkr, fun h ↦ absurd h hrk_eq⟩
            rw [hh'_entry, hrz0, hkzn, Equiv.swap_apply_left, Equiv.swap_apply_right, hcow_z0,
              _root_.zpow_neg_one, hq₀_zn_z0, MulMemClass.coe_mul, MulMemClass.coe_mul, hϖ]
            calc
              (t₀ : F)
                = ((ϖ : F)⁻¹ * (ϖ : F)) * ((ϖ : F) * (ϖ : F)⁻¹) * (t₀ : F) := by
                    rw [inv_mul_cancel₀ hϖ_ne, mul_inv_cancel₀ hϖ_ne, one_mul, one_mul]
              _ = (ϖ : F)⁻¹ * ((ϖ : F) * ((ϖ : F) * (t₀ : F))) * (ϖ : F)⁻¹ := by ring
          · have hk_lt_zn : k < zn := by
              rw [Fin.lt_def]
              have hklt : k.val < n := k.isLt
              have hkne : k.val ≠ n - 1 := fun hv ↦ hkzn (Fin.ext hv)
              dsimp [zn]
              omega
            obtain ⟨y, hy⟩ := exists_mul_of_mem_maximalIdeal hϖ₀ (hq₀_subdiag zn k hk_lt_zn)
            refine ⟨y, ?_, fun hlt ↦ absurd hlt hkr, fun h ↦ absurd h hrk_eq⟩
            rw [hh'_entry, hrz0, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hk_ne_z0 hkzn, hcow_z0, hcow_mid k hk_ne_z0 hkzn,
              _root_.zpow_neg_one, zpow_zero, hy, MulMemClass.coe_mul, hϖ, mul_one, ← mul_assoc,
              inv_mul_cancel₀ hϖ_ne, one_mul]
        · by_cases hkzn : k = zn
          · have hz0_lt_r : z0 < r := by
              rw [Fin.lt_def]
              have hrne : r.val ≠ 0 := fun hv ↦ hrz0 (Fin.ext hv)
              dsimp [z0]
              omega
            obtain ⟨y, hy⟩ := exists_mul_of_mem_maximalIdeal hϖ₀ (hq₀_subdiag r z0 hz0_lt_r)
            refine ⟨y, ?_, fun hlt ↦ absurd hlt hkr, fun h ↦ absurd h hrk_eq⟩
            rw [hh'_entry, hkzn, Equiv.swap_apply_of_ne_of_ne hrz0 hr_ne_zn,
              Equiv.swap_apply_right, hcow_mid r hrz0 hr_ne_zn, hcow_z0, zpow_zero,
              _root_.zpow_neg_one, hy, MulMemClass.coe_mul, hϖ, one_mul]
            calc
              (y : F) = (y : F) * ((ϖ : F) * (ϖ : F)⁻¹) := by
                  rw [mul_inv_cancel₀ hϖ_ne, mul_one]
              _ = (ϖ : F) * (y : F) * (ϖ : F)⁻¹ := by ring
          · refine ⟨q₀.1 r k, ?_, fun hlt ↦ absurd hlt hkr, fun h ↦ absurd h hrk_eq⟩
            rw [hh'_entry, Equiv.swap_apply_of_ne_of_ne hrz0 hr_ne_zn,
              Equiv.swap_apply_of_ne_of_ne hk_ne_z0 hkzn, hcow_mid r hrz0 hr_ne_zn,
              hcow_mid k hk_ne_z0 hkzn, zpow_zero]
            ring
  let A : Matrix (Fin n) (Fin n) 𝒪[F] := fun r k ↦ Classical.choose (hh'_mem_int r k)
  have hA_spec := fun r k ↦ Classical.choose_spec (hh'_mem_int r k)
  have hh'_iwahori : h' ∈ iwahoriSubgroup F n :=
    iwahoriDoubleCoset_mem_iwahoriSubgroup_of_matrix_lift A
      (fun r k ↦ (hA_spec r k).1)
      (fun r k hkr ↦ (hA_spec r k).2.1 hkr)
      (fun r ↦ (hA_spec r r).2.2 rfl)
  have hh₀ : h' * b₂ ∈ iwahoriSubgroup F n :=
    (iwahoriSubgroup F n).mul_mem hh'_iwahori hb₂
  have hx₀_eq :
      integralGLHom F n b₁₀ * monomialGL ϖ (affineRefl n hn) * b₂ =
        TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
            ((lift x₀ : F) * (ϖ : F)) *
          monomialGL ϖ (affineRefl n hn) * (h' * b₂) := by
    have hv_map : integralGLHom F n v₀ =
        TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
          ((lift x₀ : F) * (ϖ : F)) := by
      dsimp [v₀]
      rw [integralGLHom_transvectionUnit, MulMemClass.coe_mul, hϖ]
    have hq_map : integralGLHom F n q₀ =
        (TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
          ((lift x₀ : F) * (ϖ : F)))⁻¹ * integralGLHom F n b₁₀ := by
      dsimp [q₀]
      rw [map_mul, map_inv, hv_map]
    dsimp [h']
    rw [hq_map]
    group
  refine ⟨x₀, ⟨h' * b₂, hh₀, hx₀_eq⟩, ?_⟩
  rintro y ⟨h, hh, hy⟩
  exact (simpleReflCosetAffine_eq_of_mul_eq_of_irreducible hϖ₀ hϖ n hn lift hlift hh₀ hh
    (hx₀_eq.symm.trans hy)).symm

/-- **Rank-1 left-coset decomposition for `affineRefl n hn`** over a discrete valuation ring:
every `g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)` factors as
`simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn) * h` for a unique
`x : 𝓀[F]` and some `h ∈ iwahoriSubgroup F n`. -/
theorem simpleReflCosetAffine_existsUnique_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) {g : GL (Fin n) F}
    (hg : g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)) :
    ∃! x : 𝓀[F], ∃ h ∈ iwahoriSubgroup F n,
      g = simpleReflCosetAffineLower F ϖ n hn x *
        monomialGL ϖ (affineRefl n hn) * h := by
  simpa only [simpleReflCosetAffineLower] using
    simpleReflCosetAffine_existsUnique_of_section_of_irreducible hϖ₀ hϖ n hn
      (simpleReflCosetResidueLift F) (simpleReflCosetResidueLift_residue F) hg

/-- Decomposition of `iwahoriDoubleCosetSet F ϖ (affineRefl n hn)` into left cosets of
`iwahoriSubgroup F n` indexed by `x : 𝓀[F]` over a discrete valuation ring. -/
theorem iwahoriDoubleCosetSet_affineRefl_eq_iUnion_of_irreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) :
    iwahoriDoubleCosetSet F ϖ (affineRefl n hn) =
      ⋃ x : 𝓀[F],
        (simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn)) •
          (iwahoriSubgroup F n : Set (GL (Fin n) F)) := by
  ext g
  rw [Set.mem_iUnion]
  constructor
  · intro hg
    obtain ⟨x, ⟨h, hh, rfl⟩, _⟩ :=
      simpleReflCosetAffine_existsUnique_of_irreducible hϖ₀ hϖ n hn hg
    exact ⟨x, h, hh, rfl⟩
  · rintro ⟨x, h, hh, rfl⟩
    exact simpleReflCosetAffine_mem_iwahoriDoubleCosetSet_of_irreducible hϖ₀ hϖ n hn x hh

/-- Canonical bijection `k_F ≃ I_n(F) \dot{s}_{\mathrm{aff}} I_n(F) / I_n(F)` over a discrete
valuation ring. -/
noncomputable def simpleReflCosetAffineQuotientEquivOfIrreducible
    {ϖ : Fˣ} {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (hn : 2 ≤ n) :
    𝓀[F] ≃ iwahoriDoubleCosetLeftQuotient F ϖ (affineRefl n hn) := by
  refine Equiv.ofBijective
    (fun x : 𝓀[F] ↦
      ⟨QuotientGroup.mk
          (simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn)),
        (mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mpr
          (by
            simpa using simpleReflCosetAffine_mem_iwahoriDoubleCosetSet_of_irreducible
              hϖ₀ hϖ n hn x (iwahoriSubgroup F n).one_mem)⟩)
    ⟨?_, ?_⟩
  · intro x₁ x₂ heq
    have hrel :
        (simpleReflCosetAffineLower F ϖ n hn x₁ * monomialGL ϖ (affineRefl n hn))⁻¹ *
            (simpleReflCosetAffineLower F ϖ n hn x₂ * monomialGL ϖ (affineRefl n hn)) ∈
          iwahoriSubgroup F n :=
      QuotientGroup.eq.mp (congrArg Subtype.val heq)
    have hprod :
        simpleReflCosetAffineLower F ϖ n hn x₁ * monomialGL ϖ (affineRefl n hn) *
            ((simpleReflCosetAffineLower F ϖ n hn x₁ * monomialGL ϖ (affineRefl n hn))⁻¹ *
              (simpleReflCosetAffineLower F ϖ n hn x₂ * monomialGL ϖ (affineRefl n hn))) =
          simpleReflCosetAffineLower F ϖ n hn x₂ * monomialGL ϖ (affineRefl n hn) * 1 := by
      group
    exact simpleReflCosetAffine_eq_of_mul_eq_of_irreducible hϖ₀ hϖ n hn
      (simpleReflCosetResidueLift F) (simpleReflCosetResidueLift_residue F)
      hrel (iwahoriSubgroup F n).one_mem hprod
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨x, ⟨h, hh, rfl⟩, _⟩ :=
        simpleReflCosetAffine_existsUnique_of_irreducible hϖ₀ hϖ n hn
          ((mem_iwahoriDoubleCosetLeftQuotient_mk_iff ϖ).mp hq)
      refine ⟨x, Subtype.ext ?_⟩
      rw [QuotientGroup.eq]
      have hcancel :
          (simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn))⁻¹ *
              (simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn) * h) =
            h := by group
      rwa [hcancel]

end AffineReflDVR

section AffineReflLocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Over a non-archimedean local field with uniformizer `ϖ`, every
`simpleReflCosetAffineLower F ϖ n hn x` belongs to `iwahoriSubgroup F n`. -/
theorem simpleReflCosetAffineLower_mem_iwahoriSubgroup
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F]) :
    simpleReflCosetAffineLower F ϖ n hn x ∈ iwahoriSubgroup F n := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact simpleReflCosetAffineLower_mem_iwahoriSubgroup_of_irreducible hϖ₀ hϖ_coe n hn x

/-- Over a non-archimedean local field with uniformizer `ϖ`, every product
`simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn) * h` (`h ∈ I_n(F)`) lies
in `iwahoriDoubleCosetSet F ϖ (affineRefl n hn)`. -/
theorem simpleReflCosetAffine_mem_iwahoriDoubleCosetSet
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (hn : 2 ≤ n) (x : 𝓀[F])
    {h : GL (Fin n) F} (hh : h ∈ iwahoriSubgroup F n) :
    simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn) * h ∈
      iwahoriDoubleCosetSet F ϖ (affineRefl n hn) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact simpleReflCosetAffine_mem_iwahoriDoubleCosetSet_of_irreducible hϖ₀ hϖ_coe n hn x hh

/-- **Rank-1 left-coset decomposition for `affineRefl n hn`** over a non-archimedean local field
(general residue section): for any uniformizer `ϖ` and section `lift : 𝓀[F] → 𝒪[F]` of
`IsLocalRing.residue 𝒪[F]`, every `g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)` writes as
`(1 + (lift x : F) * (ϖ : F) E_{n-1, 0}) * monomialGL ϖ (affineRefl n hn) * h` for a unique
`x : 𝓀[F]` and some `h ∈ iwahoriSubgroup F n`. -/
theorem simpleReflCosetAffine_existsUnique_of_section
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (hn : 2 ≤ n)
    (lift : 𝓀[F] → 𝒪[F]) (hlift : ∀ x : 𝓀[F], IsLocalRing.residue 𝒪[F] (lift x) = x)
    {g : GL (Fin n) F} (hg : g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)) :
    ∃! x : 𝓀[F], ∃ h ∈ iwahoriSubgroup F n,
      g = TauCeti.transvectionUnit (simpleReflCosetAffine_index_ne n hn)
          ((lift x : F) * (ϖ : F)) * monomialGL ϖ (affineRefl n hn) * h := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact simpleReflCosetAffine_existsUnique_of_section_of_irreducible
    hϖ₀ hϖ_coe n hn lift hlift hg

/-- **Rank-1 left-coset decomposition for `affineRefl n hn`** over a non-archimedean local field:
for any uniformizer `ϖ`, every `g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)` factors as
`simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn) * h` for a unique
`x : 𝓀[F]` and some `h ∈ iwahoriSubgroup F n`. -/
theorem simpleReflCosetAffine_existsUnique
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (hn : 2 ≤ n)
    {g : GL (Fin n) F} (hg : g ∈ iwahoriDoubleCosetSet F ϖ (affineRefl n hn)) :
    ∃! x : 𝓀[F], ∃ h ∈ iwahoriSubgroup F n,
      g = simpleReflCosetAffineLower F ϖ n hn x *
        monomialGL ϖ (affineRefl n hn) * h := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact simpleReflCosetAffine_existsUnique_of_irreducible hϖ₀ hϖ_coe n hn hg

/-- Decomposition of `iwahoriDoubleCosetSet F ϖ (affineRefl n hn)` into left cosets of
`iwahoriSubgroup F n` indexed by `x : 𝓀[F]` over a non-archimedean local field. -/
theorem iwahoriDoubleCosetSet_affineRefl_eq_iUnion
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (hn : 2 ≤ n) :
    iwahoriDoubleCosetSet F ϖ (affineRefl n hn) =
      ⋃ x : 𝓀[F],
        (simpleReflCosetAffineLower F ϖ n hn x * monomialGL ϖ (affineRefl n hn)) •
          (iwahoriSubgroup F n : Set (GL (Fin n) F)) := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact iwahoriDoubleCosetSet_affineRefl_eq_iUnion_of_irreducible hϖ₀ hϖ_coe n hn

/-- Canonical bijection `k_F ≃ I_n(F) \dot{s}_{\mathrm{aff}} I_n(F) / I_n(F)` over a
non-archimedean local field. -/
noncomputable def simpleReflCosetAffineQuotientEquiv
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (hn : 2 ≤ n) :
    𝓀[F] ≃ iwahoriDoubleCosetLeftQuotient F ϖ (affineRefl n hn) := by
  have hspec :=
    Classical.choose_spec ((TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ)
  exact simpleReflCosetAffineQuotientEquivOfIrreducible hspec.1 hspec.2 n hn

/-- The cardinal `Nat.card` of left `I_n(F)`-cosets in `I_n(F) \dot{s}_{\mathrm{aff}} I_n(F)` over
a non-archimedean local field equals `Nat.card 𝓀[F]`. -/
theorem simpleReflCosetAffine_natCard_leftQuotient
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (iwahoriDoubleCosetLeftQuotient F ϖ (affineRefl n hn)) = Nat.card 𝓀[F] :=
  (Nat.card_congr (simpleReflCosetAffineQuotientEquiv F hϖ n hn)).symm

end AffineReflLocalField

end AffineReflCosets

end PadicGroups
