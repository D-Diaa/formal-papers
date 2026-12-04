module

public import PaperLib.Combinatorics.DifferenceSet.CayleyTransfer
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Data.ZMod.PrincipalUnits
public import TauCeti.RepresentationTheory.CharacterTable.Table

import PaperLib.RepresentationTheory.Character.GroupFourier
import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.RepresentationTheory.CharacterTable.Galois

/-!
# Spectra, Splitting Fields, and Algebraic Degrees of Normal Cayley Digraphs

This module develops the complex adjacency spectral theory, cyclotomic Galois stabilizer theory,
algebraic-degree formulas, generator equivalence classes, and integrality criteria for finite
normal and abelian right-translation Cayley digraphs `Digraph.rightCayley G S` (allowing arbitrary,
not necessarily inverse-closed and possibly looped connection sets `S : Set G`):

1. **Normal connection sets and simple-graph bridges**: `Group.IsNormalSet S`, closure laws,
   automatic normality over commutative groups, `Digraph.rightCayley G S = Digraph.cayley G S` for
   normal `S`, and `(SimpleGraph.rightCayley S).toDigraph = Digraph.rightCayley G S` (with equal
   adjacency matrices and characteristic polynomials) when `1 ∉ S` and `S⁻¹ = S`.
2. **Zieschang–Ito–Babai complex spectral theorem**: transpose convolution `(Aᵀ *ᵥ u) = 𝟏_S ⋆ u`
   and group Fourier inversion factor `((Digraph.rightCayley G S).adjMatrix ℂ).charpoly` into
   linear factors at `SimpleGraph.normalCayleyCharVal S (ρ i)` of multiplicity
   `(Module.finrank ℂ (V i)) ^ 2`, identifying the complex root set and splitting field
   `Digraph.rightCayleySplittingField G S`.
3. **Modular unit reduction, coprime power stabilizers, and algebraic degree formulas**:
   `ZMod.card_ker_unitsMap`, `ZMod.index_comap_unitsMap`,
   `ZMod.totient_div_card_dvd_of_map_unitsMap_le`, `Group.powerStabilizer`,
   `Group.orderPowerStabilizer`, cyclotomic containment `SF ≤ ℚ(ζ_m)`, Galois equivariance
   `σ (λ_S(ρ)) = λ_{S^u}(ρ)`, fixing-subgroup characterization via character completeness, and the
   Wang–Arezoomand–Feng / Lu–Mönius degree formulas.
4. **Generator equivalence classes and Alperin–Peterson integrality criterion**: `Group.genClass`,
   coprime power characterization, `Group.genClassEquivUnitsZMod`, `(genClass g).ncard =
   (orderOf g).totient`, and equivalence of `Module.finrank ℚ SF = 1`, `SF = ⊥`, integer roots,
   `powerStabilizer G S = ⊤`, and `∀ s ∈ S, Group.genClass s ⊆ S`.
5. **Concrete witnesses**: algebraic degrees `2`, `1`, and `4` on `Multiplicative (ZMod 5)` (both
   symmetric and non-symmetric) and normal/non-normal witnesses on `DihedralGroup 3`.

## Main declarations

- `Group.IsNormalSet`, `Group.isNormalSet_of_commGroup`, `Group.isNormalSet_of_isMulCommutative`,
  `Digraph.rightCayley_eq_cayley_of_isNormalSet`, `SimpleGraph.toDigraph_rightCayley_eq`,
  `SimpleGraph.toDigraph_adjMatrix`, `SimpleGraph.adjMatrix_rightCayley_eq_digraphAdjMatrix`,
  `SimpleGraph.charpoly_adjMatrix_rightCayley_eq_digraph`, `Digraph.rightCayleySplittingField`,
  `Digraph.finiteDimensional_rightCayleySplittingField`.
- `Digraph.charpoly_adjMatrix_rightCayley_complex`,
  `Digraph.mem_rootSet_charpoly_adjMatrix_rightCayley_iff`,
  `Digraph.rootSet_charpoly_adjMatrix_rightCayley_eq_range`,
  `Digraph.rightCayleySplittingField_eq_adjoin_range`,
  `Digraph.adjoin_rootSet_charpoly_adjMatrix_rightCayley_eq`.
- `ZMod.card_ker_unitsMap`, `ZMod.index_comap_unitsMap`,
  `ZMod.totient_div_card_dvd_of_map_unitsMap_le`, `Group.instNeZeroExponent`,
  `Group.powerStabilizer`, `Group.orderPowerStabilizer`,
  `Group.orderPowerStabilizer_eq_comap_unitsMap`, `Group.totient_card_div_orderPowerStabilizer_eq`.
- `Digraph.rightCayleySplittingField_le_cyclotomic`, `Digraph.map_normalCayleyCharVal_eq_image_pow`,
  `Digraph.forall_mem_rightCayleySplittingField_apply_eq_iff_mem_powerStabilizer`,
  `Digraph.finrank_rightCayleySplittingField_mul_card_powerStabilizer`,
  `Digraph.card_powerStabilizer_dvd_totient_exponent`,
  `Digraph.finrank_rightCayleySplittingField_eq_totient_exponent_div`,
  `Digraph.finrank_rightCayleySplittingField_mul_card_orderPowerStabilizer`,
  `Digraph.card_orderPowerStabilizer_dvd_totient_card`,
  `Digraph.finrank_rightCayleySplittingField_eq_totient_card_div`,
  `Digraph.finrank_rightCayleySplittingField_abelian_eq_totient_card_div`,
  `Digraph.finrank_rightCayleySplittingField_abelian_eq_totient_exponent_div`,
  `Digraph.finrank_adjoin_rootSet_rightCayley_eq_totient_exponent_div`,
  `Digraph.finrank_adjoin_rootSet_rightCayley_eq_totient_card_div`.
- `Group.genClass`, `Group.genClass_eq_or_disjoint`, `Group.pow_mem_genClass_iff_coprime`,
  `Group.genClassEquivUnitsZMod`, `Group.ncard_genClass_eq_totient_orderOf`,
  `Group.ncard_genClass_eq_totient_orderOf_of_finite`,
  `Digraph.powerStabilizer_eq_top_iff_forall_genClass_subset`,
  `Digraph.finrank_rightCayleySplittingField_eq_one_iff`,
  `Digraph.rightCayleySplittingField_eq_bot_iff`,
  `Digraph.forall_rootSet_rightCayley_mem_int_iff`.
- `Digraph.finrank_rightCayleySplittingField_zmod5_pair`,
  `Digraph.finrank_rightCayleySplittingField_zmod5_four`,
  `Digraph.finrank_rightCayleySplittingField_zmod5_singleton`,
  `Digraph.finrank_rightCayleySplittingField_dihedral3_rotations`,
  `Group.not_isNormalSet_dihedral3_sr_zero`.
-/

public section

open scoped BigOperators Matrix Pointwise Polynomial

/-! ### 1. Normal Connection Subsets and Bridges Between Simple and Directed Cayley Graphs -/

namespace Group

section IsNormalSet

variable {G : Type*} [Group G]

/-- A subset `S` of a group `G` is a **normal subset** (conjugation-invariant) if `t * s * t⁻¹ ∈ S`
for all `s ∈ S` and `t : G`. -/
def IsNormalSet (S : Set G) : Prop := ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S

/-- Definitional unfolding of `Group.IsNormalSet`. -/
lemma isNormalSet_def (S : Set G) : IsNormalSet S = ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S := (rfl)

@[simp, grind =] theorem isNormalSet_iff {S : Set G} :
    IsNormalSet S ↔ ∀ s ∈ S, ∀ t : G, t * s * t⁻¹ ∈ S := Iff.rfl

/-- Conjugation preserves and reflects membership in a normal subset `S`. -/
theorem IsNormalSet.conj_mem_iff {S : Set G} (hS : IsNormalSet S) (s t : G) :
    t * s * t⁻¹ ∈ S ↔ s ∈ S :=
  ⟨fun h ↦ by simpa [mul_assoc] using hS (t * s * t⁻¹) h t⁻¹, fun h ↦ hS s h t⟩

/-- Normal subsets are closed under `IsConj`. -/
theorem IsNormalSet.mem_of_isConj {S : Set G} (hS : IsNormalSet S) {x y : G}
    (hxy : IsConj x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hxy; exact hS x hx c

/-- The empty subset of a group is normal. -/
theorem isNormalSet_empty : IsNormalSet (∅ : Set G) := fun _ hs _ ↦ hs.elim

/-- The universal subset `Set.univ` of a group is normal. -/
theorem isNormalSet_univ : IsNormalSet (Set.univ : Set G) := fun _ _ _ ↦ Set.mem_univ _

/-- The identity singleton `{1}` of a group is normal. -/
theorem isNormalSet_singleton_one : IsNormalSet ({(1 : G)} : Set G) := fun s hs t ↦ by
  rw [Set.mem_singleton_iff.mp hs, mul_one, mul_inv_cancel]; exact Set.mem_singleton 1

/-- Binary union of normal subsets is normal. -/
theorem IsNormalSet.union {S T : Set G} (hS : IsNormalSet S) (hT : IsNormalSet T) :
    IsNormalSet (S ∪ T) :=
  fun s hs t ↦ hs.elim (fun h ↦ Or.inl (hS s h t)) (fun h ↦ Or.inr (hT s h t))

/-- Indexed union of normal subsets is normal. -/
theorem IsNormalSet.iUnion {ι : Sort*} {S : ι → Set G} (hS : ∀ i, IsNormalSet (S i)) :
    IsNormalSet (⋃ i, S i) := fun s hs t ↦ by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs; exact Set.mem_iUnion.mpr ⟨i, hS i s hi t⟩

/-- Binary intersection of normal subsets is normal. -/
theorem IsNormalSet.inter {S T : Set G} (hS : IsNormalSet S) (hT : IsNormalSet T) :
    IsNormalSet (S ∩ T) := fun s hs t ↦ ⟨hS s hs.1 t, hT s hs.2 t⟩

/-- Set difference of normal subsets is normal. -/
theorem IsNormalSet.sdiff {S T : Set G} (hS : IsNormalSet S) (hT : IsNormalSet T) :
    IsNormalSet (S \ T) := fun s hs t ↦ ⟨hS s hs.1 t, fun h ↦ hs.2 ((hT.conj_mem_iff s t).mp h)⟩

/-- Set complement of a normal subset is normal. -/
theorem IsNormalSet.compl {S : Set G} (hS : IsNormalSet S) : IsNormalSet Sᶜ :=
  fun s hs t h ↦ hs ((hS.conj_mem_iff s t).mp h)

/-- Elementwise inverse `S⁻¹` of a normal subset `S` is normal. -/
theorem IsNormalSet.inv {S : Set G} (hS : IsNormalSet S) : IsNormalSet S⁻¹ := fun s hs t ↦ by
  rw [Set.mem_inv] at hs ⊢
  have hinv : (t * s * t⁻¹)⁻¹ = t * s⁻¹ * t⁻¹ := by group
  rw [hinv]; exact hS s⁻¹ hs t

/-- Image of a normal subset under a natural-number power map `g ↦ g ^ k` is normal. -/
theorem IsNormalSet.image_pow {S : Set G} (hS : IsNormalSet S) (k : ℕ) :
    IsNormalSet ((· ^ k) '' S) := by
  rintro _ ⟨s, hs, rfl⟩ t
  exact ⟨t * s * t⁻¹, hS s hs t, by simpa only [MulAut.conj_apply] using
    (map_pow (MulAut.conj t) s k).symm⟩

/-- Image of a normal subset under an integer power map `g ↦ g ^ k` is normal. -/
theorem IsNormalSet.image_zpow {S : Set G} (hS : IsNormalSet S) (k : ℤ) :
    IsNormalSet ((· ^ k) '' S) := by
  rintro _ ⟨s, hs, rfl⟩ t
  exact ⟨t * s * t⁻¹, hS s hs t, by simpa only [MulAut.conj_apply] using
    (map_zpow (MulAut.conj t) s k).symm⟩

/-- Every subset of a group with commutative multiplication is a normal subset. -/
theorem isNormalSet_of_isMulCommutative [IsMulCommutative G] (S : Set G) : IsNormalSet S :=
  fun s hs t ↦ by rwa [IsMulCommutative.is_comm.comm t s, mul_inv_cancel_right]

end IsNormalSet

/-- Every subset of a commutative group `G` is a normal subset. -/
theorem isNormalSet_of_commGroup {G : Type*} [CommGroup G] (S : Set G) : IsNormalSet S :=
  isNormalSet_of_isMulCommutative S

end Group

namespace Digraph

/-- When `S` is a normal subset of `G`, `Digraph.rightCayley G S = Digraph.cayley G S`. -/
theorem rightCayley_eq_cayley_of_isNormalSet {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsNormalSet S) : rightCayley G S = cayley G S := by
  ext x y; rw [rightCayley_adj, cayley_adj]
  have hconj : x⁻¹ * (y * x⁻¹) * (x⁻¹)⁻¹ = x⁻¹ * y := by group
  rw [← hconj]; exact (hS.conj_mem_iff (y * x⁻¹) x⁻¹).symm

end Digraph

namespace SimpleGraph

/-- For a loopless (`1 ∉ S`) symmetric (`S⁻¹ = S`) connection set `S`, the bidirected digraph of
`SimpleGraph.rightCayley S` equals `Digraph.rightCayley G S`. -/
theorem toDigraph_rightCayley_eq {G : Type*} [Group G] {S : Set G} (h1 : (1 : G) ∉ S)
    (hSymm : S⁻¹ = S) : (rightCayley S).toDigraph = Digraph.rightCayley G S := by
  ext u v
  rw [toDigraph_adj, rightCayley_adj_iff_mem_of_notMem_one h1 hSymm, Digraph.rightCayley_adj]

/-- The `(0, 1)`-adjacency matrix of `Γ.toDigraph` equals `Γ.adjMatrix R`. -/
theorem toDigraph_adjMatrix {V : Type*} (Γ : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel Γ.Adj] : Γ.toDigraph.adjMatrix R = Γ.adjMatrix R := by
  classical ext u v; rw [Digraph.adjMatrix_apply, adjMatrix_apply, toDigraph_adj]; split_ifs <;> rfl

/-- When `1 ∉ S` and `S⁻¹ = S`, `(SimpleGraph.rightCayley S).adjMatrix R` coincides with
`(Digraph.rightCayley G S).adjMatrix R`. -/
theorem adjMatrix_rightCayley_eq_digraphAdjMatrix {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S) (R : Type*) [Zero R] [One R]
    [DecidableRel (rightCayley S).Adj] :
    (rightCayley S).adjMatrix R = (Digraph.rightCayley G S).adjMatrix R := by
  rw [← toDigraph_adjMatrix, toDigraph_rightCayley_eq h1 hSymm]

/-- When `1 ∉ S` and `S⁻¹ = S`, the adjacency characteristic polynomial of
`SimpleGraph.rightCayley S` over `R` coincides with that of `Digraph.rightCayley G S`. -/
theorem charpoly_adjMatrix_rightCayley_eq_digraph {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S) (R : Type*) [CommRing R]
    [DecidableRel (rightCayley S).Adj] :
    ((rightCayley S).adjMatrix R).charpoly = ((Digraph.rightCayley G S).adjMatrix R).charpoly := by
  rw [adjMatrix_rightCayley_eq_digraphAdjMatrix h1 hSymm R]

end SimpleGraph

/-! ### 2. Zieschang–Ito–Babai Complex Spectral Theorem for Normal Cayley Digraphs -/

namespace Digraph

section SplittingFieldDef

/-- The **rational splitting field** $\mathbb{SF}(\mathrm{Cay}_R(G, S)) \subseteq \mathbb{C}$ of
`Digraph.rightCayley G S`, generated over `ℚ` by the complex roots of its rational adjacency
characteristic polynomial. -/
noncomputable def rightCayleySplittingField (G : Type*) [Group G] [Fintype G] (S : Set G) :
    IntermediateField ℚ ℂ :=
  let _ := Classical.decEq G
  IntermediateField.adjoin ℚ (((rightCayley G S).adjMatrix ℚ).charpoly.rootSet ℂ)

/-- Definitional unfolding of `Digraph.rightCayleySplittingField`. -/
lemma rightCayleySplittingField_def (G : Type*) [Group G] [Fintype G] (S : Set G) :
    rightCayleySplittingField G S =
      let _ := Classical.decEq G
      IntermediateField.adjoin ℚ (((rightCayley G S).adjMatrix ℚ).charpoly.rootSet ℂ) := (rfl)

@[simp] theorem rightCayleySplittingField_eq_adjoin {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Set G) :
    rightCayleySplittingField G S =
      IntermediateField.adjoin ℚ (((rightCayley G S).adjMatrix ℚ).charpoly.rootSet ℂ) := by
  rw [rightCayleySplittingField_def]; congr!

/-- `Digraph.rightCayleySplittingField G S` is finite-dimensional over `ℚ`. -/
instance finiteDimensional_rightCayleySplittingField (G : Type*) [Group G] [Fintype G]
    (S : Set G) : FiniteDimensional ℚ (rightCayleySplittingField G S) := by
  classical
  rw [rightCayleySplittingField_eq_adjoin]
  let p : ℚ[X] := ((rightCayley G S).adjMatrix ℚ).charpoly
  have hp : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have _ : Finite (p.rootSet ℂ) := Polynomial.rootSet_finite p ℂ
  exact IntermediateField.finiteDimensional_adjoin fun z hz ↦
    isAlgebraic_iff_isIntegral.mp ⟨p, hp, (Polynomial.mem_rootSet.mp hz).2⟩

/-- `Module.finrank ℚ (Digraph.rightCayleySplittingField G S)` is strictly positive. -/
theorem finrank_rightCayleySplittingField_pos (G : Type*) [Group G] [Fintype G] (S : Set G) :
    0 < Module.finrank ℚ (rightCayleySplittingField G S) := Module.finrank_pos

end SplittingFieldDef

section ZieschangDigraph

variable {G : Type*} [Group G] [Fintype G]

private lemma transpose_adjMatrix_rightCayley_mulVec_eq_groupConv (S : Set G) (u : G → ℂ) :
    ((rightCayley G S).adjMatrix ℂ)ᵀ *ᵥ u = TauCeti.groupConv (S.indicator 1) u := by
  classical
  funext y; rw [Matrix.mulVec, dotProduct, TauCeti.groupConv_apply]
  refine (Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight y)) _ _ fun r ↦ ?_).symm
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, Matrix.transpose_apply,
    adjMatrix_apply, rightCayley_adj, Set.indicator_apply, Pi.one_apply]
  have hinv : y * (r⁻¹ * y)⁻¹ = r := by group
  rw [hinv]

private lemma fourierTransform_transpose_adjMatrix_mulVec {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {S : Set G} (hConj : Group.IsNormalSet S)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (u : G → ℂ) :
    TauCeti.fourierTransform (((rightCayley G S).adjMatrix ℂ)ᵀ *ᵥ u) ρ =
      SimpleGraph.normalCayleyCharVal S ρ • TauCeti.fourierTransform u ρ := by
  classical
  let f : G → ℂ := S.indicator 1
  have hf_conj : ∀ s t : G, f (t * s * t⁻¹) = f s := fun s t ↦ by
    simp only [f, Set.indicator_apply, Pi.one_apply, hConj.conj_mem_iff]
  have hscalar :
      TauCeti.fourierTransform f ρ = SimpleGraph.normalCayleyCharVal S ρ • LinearMap.id := by
    rw [TauCeti.fourierTransform_of_isConjInvariant hf_conj ρ,
      SimpleGraph.normalCayleyCharVal_eq_sum_div_finrank]
    have hsum : ∑ s : G, f s * ρ.character s = ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character g := by
      simp only [f, Set.indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul]
      exact (Finset.sum_filter (s := Finset.univ) (p := (· ∈ S)) (f := ρ.character)).symm
    rw [hsum]
  rw [transpose_adjMatrix_rightCayley_mulVec_eq_groupConv, TauCeti.fourierTransform_groupConv,
    hscalar, LinearMap.smul_comp, LinearMap.id_comp]

private lemma sum_finrank_sq_eq_card_of_complete_family
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ∑ i : ι, Module.finrank ℂ (V i) ^ 2 = Fintype.card G := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  obtain ⟨d, σ, hσirr, hσind, hσsum⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  have hequiv : ∀ C : ConjClasses G, ∃ i : ι, Nonempty ((σ C).Equiv (ρ i)) := fun C ↦
    let _ := hσirr C
    TauCeti.ClassFunction.exists_nonempty_equiv (k := ℂ) (G := G) ρ hind hcard (σ C)
  choose f hf using hequiv
  have hfinj : Function.Injective f := fun C D hCD ↦ by
    by_contra hne
    exact (hσind hne).elim ((hf C).some.trans (hCD ▸ (hf D).some.symm))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by simp only [← Nat.card_eq_fintype_card, hcard]⟩
  let e : ConjClasses G ≃ ι := Equiv.ofBijective f hf_bij
  have hdim : ∀ C : ConjClasses G, d C = Module.finrank ℂ (V (e C)) := fun C ↦
    (Module.finrank_fin_fun ℂ (n := d C)).symm.trans (hf C).some.toLinearEquiv.finrank_eq
  calc ∑ i : ι, Module.finrank ℂ (V i) ^ 2
      = ∑ C : ConjClasses G, Module.finrank ℂ (V (e C)) ^ 2 :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ C : ConjClasses G, d C ^ 2 := Finset.sum_congr rfl fun C _ ↦ by rw [hdim C]
    _ = ∑ᶠ C : ConjClasses G, d C ^ 2 := (finsum_eq_sum_of_fintype _).symm
    _ = Nat.card G := hσsum
    _ = Fintype.card G := Nat.card_eq_fintype_card

private noncomputable def digraphFourierProductEquiv
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    (G → ℂ) ≃ₗ[ℂ] Π i : ι, Module.End ℂ (V i) := by
  let F : (G → ℂ) →ₗ[ℂ] Π i : ι, Module.End ℂ (V i) :=
    { toFun := fun u i ↦ TauCeti.fourierTransform u (ρ i)
      map_add' := fun u v ↦ by ext i x; simp
      map_smul' := fun c u ↦ by ext i x; simp }
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]; intro u hu; funext s
    rw [TauCeti.fourier_inversion ρ hind hcard u s]
    have h0 : ∀ i : ι, TauCeti.fourierTransform u (ρ i) = 0 := congrFun hu
    simp [h0]
  have hfin : Module.finrank ℂ (G → ℂ) = Module.finrank ℂ (Π i : ι, Module.End ℂ (V i)) := by
    rw [Module.finrank_pi, Module.finrank_pi_fintype]
    simp only [Module.finrank_linearMap, ← sq]
    exact (sum_finrank_sq_eq_card_of_complete_family ρ hind hcard).symm
  exact LinearEquiv.ofInjective F hinj |>.trans
    (LinearEquiv.ofTop (LinearMap.range F)
      (Submodule.eq_top_of_finrank_eq
        (by rw [(LinearEquiv.ofInjective F hinj).finrank_eq.symm, hfin])))

/-- **Zieschang–Ito–Babai complex spectral theorem for normal Cayley digraphs**: for any finite
group `G` and any normal subset `S : Set G` (not necessarily symmetric and possibly containing `1`),
the complex adjacency characteristic polynomial of `Digraph.rightCayley G S` factors as
$$\chi_{A(\mathrm{Cay}_R(G, S))}(X) =
\prod_{i \in \iota} \bigl(X - \lambda_S(\rho_i)\bigr)^{(\dim_{\mathbb{C}} V_i)^2}$$
over any complete family $\{\rho_i\}_{i \in \iota}$ of pairwise inequivalent irreducible complex
representations of `G`. -/
theorem charpoly_adjMatrix_rightCayley_complex [DecidableEq G] {S : Set G}
    (hConj : Group.IsNormalSet S) {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ((rightCayley G S).adjMatrix ℂ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (SimpleGraph.normalCayleyCharVal S (ρ i))) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  classical
  let A : Matrix G G ℂ := (rightCayley G S).adjMatrix ℂ
  let e : (G → ℂ) ≃ₗ[ℂ] Π i : ι, Module.End ℂ (V i) := digraphFourierProductEquiv ρ hind hcard
  let Φ : (Π i : ι, Module.End ℂ (V i)) →ₗ[ℂ] (Π i : ι, Module.End ℂ (V i)) := e.conj Aᵀ.toLin'
  have hΦ : ∀ w : Π i : ι, Module.End ℂ (V i),
      Φ w = fun i ↦ SimpleGraph.normalCayleyCharVal S (ρ i) • w i := fun w ↦ by
    set u : G → ℂ := e.symm w
    have heu : ∀ i, TauCeti.fourierTransform u (ρ i) = w i := fun i ↦
      congrFun (e.apply_symm_apply w) i
    ext i x
    have hact : TauCeti.fourierTransform (Aᵀ.toLin' u) (ρ i) =
        SimpleGraph.normalCayleyCharVal S (ρ i) • w i := by
      rw [Matrix.toLin'_apply, fourierTransform_transpose_adjMatrix_mulVec hConj (ρ i) u, heu i]
    exact LinearMap.congr_fun hact x
  let B := Pi.basis (fun i : ι ↦ Module.finBasis ℂ (Module.End ℂ (V i)))
  have hmat : LinearMap.toMatrix B B Φ =
      Matrix.diagonal (fun p ↦ SimpleGraph.normalCayleyCharVal S (ρ p.1)) := by
    ext p q
    have hBp : Φ (B q) = SimpleGraph.normalCayleyCharVal S (ρ q.1) • B q := by
      rw [hΦ (B q)]; ext i x
      rcases eq_or_ne i q.1 with rfl | hiq
      · simp [B]
      · simp [B, Pi.basis_apply, Pi.single_eq_of_ne hiq]
    rw [LinearMap.toMatrix_apply, hBp, map_smul, B.repr_self, Matrix.diagonal_apply]
    by_cases hpq : p = q <;> [subst hpq; skip] <;> simp [*]
  rw [← Matrix.charpoly_transpose A, ← Matrix.charpoly_toLin', ← e.charpoly_conj,
    ← LinearMap.charpoly_toMatrix Φ B, hmat, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finset.prod_eq_pow_card
      (b := Polynomial.X - Polynomial.C (SimpleGraph.normalCayleyCharVal S (ρ i))) (fun _ _ ↦ rfl),
    Finset.card_univ, Fintype.card_fin, Module.finrank_linearMap, sq]

/-- Complex root-set characterization of `((Digraph.rightCayley G S).adjMatrix ℚ).charpoly` over
any complete family of pairwise inequivalent irreducible complex representations. -/
theorem mem_rootSet_charpoly_adjMatrix_rightCayley_iff [DecidableEq G] {S : Set G}
    (hConj : Group.IsNormalSet S) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (z : ℂ) :
    z ∈ (((rightCayley G S).adjMatrix ℚ).charpoly).rootSet ℂ ↔
      ∃ i : ι, z = SimpleGraph.normalCayleyCharVal S (ρ i) := by
  have _ : Finite ι := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmonic : (((rightCayley G S).adjMatrix ℚ).charpoly).Monic := Matrix.charpoly_monic _
  have hmap : (((rightCayley G S).adjMatrix ℚ).charpoly).map (algebraMap ℚ ℂ) =
      ((rightCayley G S).adjMatrix ℂ).charpoly := by
    rw [← Matrix.charpoly_map, map_adjMatrix _ _ (map_zero _) (map_one _)]
  rw [Polynomial.mem_rootSet, and_iff_right hmonic.ne_zero, ← Polynomial.eval_map_algebraMap, hmap,
    charpoly_adjMatrix_rightCayley_complex hConj ρ hind hcard, Polynomial.eval_prod]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  refine exists_congr fun i ↦ ?_
  have _ : Nontrivial (V i) := (inferInstance : (ρ i).IsIrreducible).nontrivial
  have hpos : 0 < Module.finrank ℂ (V i) ^ 2 := pow_pos Module.finrank_pos 2
  rw [pow_eq_zero_iff hpos.ne', sub_eq_zero]

/-- Exact equality between the complex root set of
`((Digraph.rightCayley G S).adjMatrix ℚ).charpoly` and the range of
`SimpleGraph.normalCayleyCharVal` across `TauCeti.irreducibleRepresentation ℂ`. -/
theorem rootSet_charpoly_adjMatrix_rightCayley_eq_range [DecidableEq G] {S : Set G}
    (hConj : Group.IsNormalSet S) :
    (((rightCayley G S).adjMatrix ℚ).charpoly).rootSet ℂ =
      Set.range fun i : Fin (Nat.card (ConjClasses G)) ↦
        SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i) := by
  ext z
  rw [mem_rootSet_charpoly_adjMatrix_rightCayley_iff hConj
    (TauCeti.irreducibleRepresentation ℂ (G := G))
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (by simp), Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- For any normal subset `S` of a finite group `G`, `Digraph.rightCayleySplittingField G S` is
generated over `ℚ` by `SimpleGraph.normalCayleyCharVal S` across
`TauCeti.irreducibleRepresentation ℂ`. -/
theorem rightCayleySplittingField_eq_adjoin_range {S : Set G} (hConj : Group.IsNormalSet S) :
    rightCayleySplittingField G S =
      IntermediateField.adjoin ℚ
        (Set.range fun i : Fin (Nat.card (ConjClasses G)) ↦
          SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i)) := by
  classical
  rw [rightCayleySplittingField_eq_adjoin, rootSet_charpoly_adjMatrix_rightCayley_eq_range hConj]

/-- Ambient-`[DecidableEq G]` form of `Digraph.rightCayleySplittingField_eq_adjoin_range`. -/
theorem adjoin_rootSet_charpoly_adjMatrix_rightCayley_eq [DecidableEq G] {S : Set G}
    (hConj : Group.IsNormalSet S) :
    IntermediateField.adjoin ℚ (((rightCayley G S).adjMatrix ℚ).charpoly.rootSet ℂ) =
      IntermediateField.adjoin ℚ
        (Set.range fun i : Fin (Nat.card (ConjClasses G)) ↦
          SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i)) := by
  rw [← rightCayleySplittingField_eq_adjoin, rightCayleySplittingField_eq_adjoin_range hConj]

end ZieschangDigraph

end Digraph

/-! ### 3. Modular Unit Reduction and Coprime Power Stabilizers -/

namespace ZMod

private lemma totient_div_card_eq_index {m : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ) :
    m.totient / Nat.card H = H.index := by
  have hc := H.card_mul_index
  rw [Nat.card_eq_fintype_card (α := (ZMod m)ˣ), card_units_eq_totient] at hc
  exact Nat.div_eq_of_eq_mul_right Nat.card_pos hc.symm

/-- When `n ∣ m` (`m ≠ 0`), the kernel of `ZMod.unitsMap h : (ZMod m)ˣ →* (ZMod n)ˣ` has
cardinality `m.totient / n.totient`. -/
theorem card_ker_unitsMap {m n : ℕ} [NeZero m] (h : n ∣ m) :
    Nat.card (unitsMap h).ker = m.totient / n.totient := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ NeZero.ne m (eq_zero_of_zero_dvd (hn0 ▸ h))
  exact (Nat.div_eq_of_eq_mul_left (Nat.totient_pos.mpr hn)
    (card_ker_unitsMap_mul_totient h).symm).symm

/-- Pulling back `H ≤ (ZMod n)ˣ` along `ZMod.unitsMap h` (`n ∣ m`, `m ≠ 0`) preserves subgroup
index. -/
theorem index_comap_unitsMap {m n : ℕ} [NeZero m] (h : n ∣ m) (H : Subgroup (ZMod n)ˣ) :
    (H.comap (unitsMap h)).index = H.index :=
  H.index_comap_of_surjective (unitsMap_surjective h)

/-- If `n ∣ m` (`m ≠ 0`) and `ZMod.unitsMap h` maps `H₁ ≤ (ZMod m)ˣ` into `H₂ ≤ (ZMod n)ˣ`, then
`n.totient / Nat.card H₂` divides `m.totient / Nat.card H₁`. -/
theorem totient_div_card_dvd_of_map_unitsMap_le {m n : ℕ} [NeZero m] (h : n ∣ m)
    {H₁ : Subgroup (ZMod m)ˣ} {H₂ : Subgroup (ZMod n)ˣ}
    (hmap : H₁.map (unitsMap h) ≤ H₂) :
    (n.totient / Nat.card H₂) ∣ (m.totient / Nat.card H₁) := by
  have _ : NeZero n := ⟨fun hn0 ↦ NeZero.ne m (eq_zero_of_zero_dvd (hn0 ▸ h))⟩
  have hle : H₁ ≤ H₂.comap (unitsMap h) := Subgroup.map_le_iff_le_comap.mp hmap
  have hdvd : (H₂.comap (unitsMap h)).index ∣ H₁.index :=
    ⟨H₁.relIndex (H₂.comap (unitsMap h)), by rw [mul_comm, Subgroup.relIndex_mul_index hle]⟩
  rw [index_comap_unitsMap h H₂] at hdvd
  rwa [totient_div_card_eq_index H₁, totient_div_card_eq_index H₂]

end ZMod

namespace Group

/-- Every finite group `G` has nonzero `Monoid.exponent G`. -/
scoped instance instNeZeroExponent (G : Type*) [Group G] [Finite G] : NeZero (Monoid.exponent G) :=
  ⟨Monoid.exponent_ne_zero_of_finite⟩

section PowerStabilizerHelpers

variable {G : Type*} [Group G]

private lemma pow_val_one_eq {m : ℕ} [NeZero m] {g : G} (hg : g ^ m = 1) :
    g ^ ((1 : (ZMod m)ˣ) : ZMod m).val = g := by
  have hcast : ((((1 : (ZMod m)ˣ) : ZMod m).val : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [ZMod.natCast_zmod_val, Units.val_one, Nat.cast_one]
  have hmod : ((1 : (ZMod m)ˣ) : ZMod m).val ≡ 1 [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ 1 m).mp hcast
  exact (pow_eq_pow_iff_modEq.mpr (hmod.of_dvd (orderOf_dvd_of_pow_eq_one hg))).trans (pow_one g)

private lemma pow_val_mul_eq {m : ℕ} [NeZero m] {g : G} (hg : g ^ m = 1) (u v : (ZMod m)ˣ) :
    (g ^ (v : ZMod m).val) ^ (u : ZMod m).val = g ^ ((u * v : (ZMod m)ˣ) : ZMod m).val := by
  rw [← pow_mul, mul_comm]
  have hcast : ((((u : ZMod m).val * (v : ZMod m).val : ℕ) : ZMod m)) =
      ((((u * v : (ZMod m)ˣ) : ZMod m).val : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Units.val_mul]
  have hmod : (u : ZMod m).val * (v : ZMod m).val ≡ ((u * v : (ZMod m)ˣ) : ZMod m).val [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mp hcast
  exact pow_eq_pow_iff_modEq.mpr (hmod.of_dvd (orderOf_dvd_of_pow_eq_one hg))

private noncomputable def unitPowPerm {m : ℕ} [NeZero m] (hm : ∀ g : G, g ^ m = 1)
    (u : (ZMod m)ˣ) : Equiv.Perm G where
  toFun g := g ^ (u : ZMod m).val
  invFun g := g ^ ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val
  left_inv g := by dsimp only; rw [pow_val_mul_eq (hm g), inv_mul_cancel, pow_val_one_eq (hm g)]
  right_inv g := by dsimp only; rw [pow_val_mul_eq (hm g), mul_inv_cancel, pow_val_one_eq (hm g)]

private lemma image_pow_val_eq_self_iff_forall {m : ℕ} [NeZero m] (hm : ∀ g : G, g ^ m = 1)
    (S : Set G) (u : (ZMod m)ˣ) :
    (fun g : G ↦ g ^ (u : ZMod m).val) '' S = S ↔ ∀ s ∈ S, s ^ (u : ZMod m).val ∈ S := by
  refine ⟨fun h s hs ↦ h ▸ ⟨s, hs, rfl⟩, fun hsub ↦ ?_⟩
  have himg : ∀ k : ℕ, (fun g : G ↦ g ^ ((u ^ k : (ZMod m)ˣ) : ZMod m).val) '' S ⊆ S := fun k ↦ by
    induction k with
    | zero => rintro _ ⟨s, hs, rfl⟩; dsimp only; rwa [pow_zero, pow_val_one_eq (hm s)]
    | succ k ih =>
      rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [pow_succ', ← pow_val_mul_eq (hm s)]
      exact hsub _ (ih ⟨s, hs, rfl⟩)
  have huinv : u⁻¹ = u ^ (orderOf u - 1) := mul_left_cancel (a := u)
    (by rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (orderOf_pos u), pow_orderOf_eq_one])
  refine Set.Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact hsub s hs) fun s hs ↦ ?_
  have hsinv : s ^ ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val ∈ S :=
    huinv ▸ himg (orderOf u - 1) ⟨s, hs, rfl⟩
  exact ⟨s ^ ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val, hsinv, by
    dsimp only; rw [pow_val_mul_eq (hm s), mul_inv_cancel, pow_val_one_eq (hm s)]⟩

private def powStabilizerOfMod {m : ℕ} [NeZero m] (hm : ∀ g : G, g ^ m = 1) (S : Set G) :
    Subgroup (ZMod m)ˣ where
  carrier := {u : (ZMod m)ˣ | (fun g : G ↦ g ^ (u : ZMod m).val) '' S = S}
  one_mem' := by
    ext x; simp only [Set.mem_image]
    exact ⟨by rintro ⟨s, hs, rfl⟩; rwa [pow_val_one_eq (hm s)],
      fun hx ↦ ⟨x, hx, pow_val_one_eq (hm x)⟩⟩
  mul_mem' {u v} hu hv := by
    have hcomp : (fun g : G ↦ g ^ ((u * v : (ZMod m)ˣ) : ZMod m).val) =
        (fun g : G ↦ g ^ (u : ZMod m).val) ∘ (fun g : G ↦ g ^ (v : ZMod m).val) :=
      funext fun g ↦ (pow_val_mul_eq (hm g) u v).symm
    rw [Set.mem_ofPred_eq, hcomp, Set.image_comp, hv, hu]
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, image_pow_val_eq_self_iff_forall hm]
    intro s hs; rw [← hu] at hs; obtain ⟨x, hx, rfl⟩ := hs
    rwa [pow_val_mul_eq (hm x), inv_mul_cancel, pow_val_one_eq (hm x)]

private lemma pow_val_unitsMap_eq {m d : ℕ} [NeZero m] (hd : d ∣ m) {g : G} (hg : g ^ d = 1)
    (u : (ZMod m)ˣ) :
    g ^ (ZMod.unitsMap hd u : ZMod d).val = g ^ (u : ZMod m).val := by
  have _ : NeZero d := ⟨fun h0 ↦ NeZero.ne m (eq_zero_of_zero_dvd (h0 ▸ hd))⟩
  have hcast : ((((ZMod.unitsMap hd u : (ZMod d)ˣ) : ZMod d).val : ℕ) : ZMod d) =
      ((u : ZMod m).val : ZMod d) := by
    rw [ZMod.natCast_zmod_val]
    change ZMod.castHom hd (ZMod d) (u : ZMod m) = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod m)]
    rw [map_natCast]
  have hmod : (ZMod.unitsMap hd u : ZMod d).val ≡ (u : ZMod m).val [MOD d] :=
    (ZMod.natCast_eq_natCast_iff _ _ d).mp hcast
  exact pow_eq_pow_iff_modEq.mpr (hmod.of_dvd (orderOf_dvd_of_pow_eq_one hg))

end PowerStabilizerHelpers

section PowerStabilizer

/-- The **exponent power-stabilizer subgroup** `H_m(G, S) ≤ (ZMod (Monoid.exponent G))ˣ` of a
subset `S` in a finite group `G`, consisting of units `u` modulo `m = Monoid.exponent G` such that
`(fun g ↦ g ^ u.val) '' S = S`. -/
noncomputable def powerStabilizer (G : Type*) [Group G] [Finite G] (S : Set G) :
    Subgroup (ZMod (Monoid.exponent G))ˣ :=
  powStabilizerOfMod Monoid.pow_exponent_eq_one S

/-- Carrier unfolding of `Group.powerStabilizer`. -/
lemma powerStabilizer_def (G : Type*) [Group G] [Finite G] (S : Set G) :
    (powerStabilizer G S : Set (ZMod (Monoid.exponent G))ˣ) =
      {u : (ZMod (Monoid.exponent G))ˣ |
        (fun g : G ↦ g ^ (u : ZMod (Monoid.exponent G)).val) '' S = S} := (rfl)

@[simp, grind =] theorem mem_powerStabilizer_iff {G : Type*} [Group G] [Finite G] {S : Set G}
    {u : (ZMod (Monoid.exponent G))ˣ} :
    u ∈ powerStabilizer G S ↔
      (fun g : G ↦ g ^ (u : ZMod (Monoid.exponent G)).val) '' S = S := Iff.rfl

/-- Elementwise characterization of membership in `Group.powerStabilizer G S`. -/
theorem mem_powerStabilizer_iff_forall {G : Type*} [Group G] [Finite G] {S : Set G}
    {u : (ZMod (Monoid.exponent G))ˣ} :
    u ∈ powerStabilizer G S ↔ ∀ s ∈ S, s ^ (u : ZMod (Monoid.exponent G)).val ∈ S :=
  image_pow_val_eq_self_iff_forall Monoid.pow_exponent_eq_one S u

/-- The **group-order power-stabilizer subgroup** `H_{|G|}(G, S) ≤ (ZMod (Fintype.card G))ˣ` of a
subset `S` in a finite group `G`, consisting of units `u` modulo `Fintype.card G` such that
`(fun g ↦ g ^ u.val) '' S = S`. -/
def orderPowerStabilizer (G : Type*) [Group G] [Fintype G] (S : Set G) :
    Subgroup (ZMod (Fintype.card G))ˣ :=
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  powStabilizerOfMod (fun _ ↦ pow_card_eq_one) S

/-- Carrier unfolding of `Group.orderPowerStabilizer`. -/
lemma orderPowerStabilizer_def (G : Type*) [Group G] [Fintype G] (S : Set G) :
    (orderPowerStabilizer G S : Set (ZMod (Fintype.card G))ˣ) =
      {u : (ZMod (Fintype.card G))ˣ |
        (fun g : G ↦ g ^ (u : ZMod (Fintype.card G)).val) '' S = S} := (rfl)

@[simp, grind =] theorem mem_orderPowerStabilizer_iff {G : Type*} [Group G] [Fintype G]
    {S : Set G} {u : (ZMod (Fintype.card G))ˣ} :
    u ∈ orderPowerStabilizer G S ↔
      (fun g : G ↦ g ^ (u : ZMod (Fintype.card G)).val) '' S = S := Iff.rfl

/-- Elementwise characterization of membership in `Group.orderPowerStabilizer G S`. -/
theorem mem_orderPowerStabilizer_iff_forall {G : Type*} [Group G] [Fintype G] {S : Set G}
    {u : (ZMod (Fintype.card G))ˣ} :
    u ∈ orderPowerStabilizer G S ↔ ∀ s ∈ S, s ^ (u : ZMod (Fintype.card G)).val ∈ S :=
  let _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  image_pow_val_eq_self_iff_forall (fun _ ↦ pow_card_eq_one) S u

/-- `Group.orderPowerStabilizer G S` is the preimage of `Group.powerStabilizer G S` under
`ZMod.unitsMap Group.exponent_dvd_card`. -/
theorem orderPowerStabilizer_eq_comap_unitsMap (G : Type*) [Group G] [Fintype G] (S : Set G) :
    orderPowerStabilizer G S =
      (powerStabilizer G S).comap (ZMod.unitsMap (exponent_dvd_card (G := G))) := by
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  ext u
  rw [Subgroup.mem_comap, mem_orderPowerStabilizer_iff_forall, mem_powerStabilizer_iff_forall]
  exact forall₂_congr fun s _ ↦ by
    rw [pow_val_unitsMap_eq (exponent_dvd_card (G := G)) (Monoid.pow_exponent_eq_one s) u]

/-- `(Fintype.card G).totient / Nat.card (orderPowerStabilizer G S) =
(Monoid.exponent G).totient / Nat.card (powerStabilizer G S)`. -/
theorem totient_card_div_orderPowerStabilizer_eq (G : Type*) [Group G] [Fintype G] (S : Set G) :
    (Fintype.card G).totient / Nat.card (orderPowerStabilizer G S) =
      (Monoid.exponent G).totient / Nat.card (powerStabilizer G S) := by
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  rw [ZMod.totient_div_card_eq_index, ZMod.totient_div_card_eq_index,
    orderPowerStabilizer_eq_comap_unitsMap, ZMod.index_comap_unitsMap]

end PowerStabilizer

end Group

/-! ### 4. Cyclotomic Galois Stabilizer and Algebraic-Degree Formulas -/

namespace Digraph

section CyclotomicCharHelper

private lemma map_char_in_cyclotomic {G V : Type*} [Group G] [Finite G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent G))
    (σ : IntermediateField.adjoin ℚ {ζ} ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ζ}) (g : G)
    (hχ : ρ.character g ∈ IntermediateField.adjoin ℚ {ζ}) :
    (σ ⟨ρ.character g, hχ⟩ : ℂ) =
      ρ.character
        (g ^ ((IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ :
          IsPrimitiveRoot ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
            (Monoid.exponent G)).autToPow ℚ σ : ZMod (Monoid.exponent G)).val) := by
  classical
  let m : ℕ := Monoid.exponent G
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL m := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  let j : ℕ := (hζL.autToPow ℚ σ : ZMod m).val
  have hσζL : σ ζL = ζL ^ j := (hζL.autToPow_spec ℚ σ).symm
  have hρgm : ρ g ^ m = 1 := by rw [← map_pow, Monoid.pow_exponent_eq_one g, map_one]
  let E := (Module.End.finite_hasEigenvalue (ρ g)).toFinset
  have hμ_pow : ∀ μ ∈ E, μ ^ m = 1 := fun μ hμ ↦
    Module.End.pow_eq_one_of_hasEigenvalue hρgm
      ((Module.End.finite_hasEigenvalue (ρ g)).mem_toFinset.1 hμ)
  have hμL : ∀ μ ∈ E, μ ∈ L := fun μ hμ ↦ hζ.mem_adjoin_of_pow_eq_one (hμ_pow μ hμ)
  have hsumL : (⟨ρ.character g, hχ⟩ : L) =
      ∑ μ ∈ E.attach,
        (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ.1) : L) * ⟨μ.1, hμL μ.1 μ.2⟩ := by
    apply Subtype.ext
    have htr := Module.End.trace_pow_eq_sum_eigenvalue_pow hmC hρgm 1
    simp only [pow_one] at htr; change ρ.character g = _
    rw [Representation.character, htr]; push_cast
    exact (Finset.sum_attach E fun μ ↦
      (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ).symm
  have hσ_eig : ∀ μ : {x // x ∈ E},
      σ ⟨μ.1, hμL μ.1 μ.2⟩ = (⟨μ.1, hμL μ.1 μ.2⟩ : L) ^ j := fun μ ↦
    hζL.map_eq_pow σ hσζL (Subtype.ext (by push_cast; exact hμ_pow μ.1 μ.2))
  have htrj := Module.End.trace_pow_eq_sum_eigenvalue_pow hmC hρgm j
  have hmapL := congrArg (fun x : L ↦ (σ x : ℂ)) hsumL
  rw [map_sum] at hmapL
  have hterm : ∑ μ ∈ E.attach,
      σ ((Module.finrank ℂ (Module.End.eigenspace (ρ g) μ.1) : L) * ⟨μ.1, hμL μ.1 μ.2⟩) =
      ∑ μ ∈ E.attach,
        (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ.1) : L) *
          (⟨μ.1, hμL μ.1 μ.2⟩ : L) ^ j :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [map_mul, map_natCast, hσ_eig μ]
  rw [hterm] at hmapL; push_cast at hmapL
  rw [hmapL, Finset.sum_attach E fun μ ↦
    (Module.finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ ^ j, ← htrj, ← map_pow]
  rfl

end CyclotomicCharHelper

section CyclotomicDegree

variable {G : Type*} [Group G] [Fintype G]

private lemma normalCayleyCharVal_mem_cyclotomic {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : Set G) (ρ : Representation ℂ G V) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    SimpleGraph.normalCayleyCharVal S ρ ∈ IntermediateField.adjoin ℚ {ζ} := by
  classical
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hχ : ∀ g : G, ρ.character g ∈ L := fun g ↦
    Representation.char_mem_of_forall_pow_eq_one_mem ρ (IsAlgClosed.splits _)
      (Monoid.pow_exponent_eq_one g) (A := L.toSubring)
      (fun μ hμ ↦ hζ.mem_adjoin_of_pow_eq_one hμ)
  rw [SimpleGraph.normalCayleyCharVal_def]
  exact L.div_mem (L.sum_mem fun g _ ↦ hχ g) (hχ 1)

/-- **Cyclotomic containment of the splitting field**: `Digraph.rightCayleySplittingField G S ≤
ℚ(e^{2πi / Monoid.exponent G})` for any normal subset `S` of a finite group `G`. -/
theorem rightCayleySplittingField_le_cyclotomic {S : Set G} (hConj : Group.IsNormalSet S) :
    rightCayleySplittingField G S ≤
      IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / Monoid.exponent G)} := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / Monoid.exponent G))
      (Monoid.exponent G) :=
    Complex.isPrimitiveRoot_exp (Monoid.exponent G) Monoid.exponent_ne_zero_of_finite
  rw [rightCayleySplittingField_eq_adjoin_range hConj, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact normalCayleyCharVal_mem_cyclotomic S (TauCeti.irreducibleRepresentation ℂ (G := G) i) hζ

/-- **Cyclotomic Galois equivariance of normalized Cayley character values**: any cyclotomic
automorphism `σ` of `ℚ(ζ)` (`ζ` a primitive `Monoid.exponent G`-th root of unity) sends
`normalCayleyCharVal S ρ` to `normalCayleyCharVal ((fun g ↦ g ^ u.val) '' S) ρ` where
`u = autToPow ℚ σ`. -/
theorem map_normalCayleyCharVal_eq_image_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : Set G) (ρ : Representation ℂ G V) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent G))
    (σ : IntermediateField.adjoin ℚ {ζ} ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ζ})
    (hval : SimpleGraph.normalCayleyCharVal S ρ ∈ IntermediateField.adjoin ℚ {ζ}) :
    (σ ⟨SimpleGraph.normalCayleyCharVal S ρ, hval⟩ : ℂ) =
      SimpleGraph.normalCayleyCharVal
        ((fun g : G ↦ g ^
          ((IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ :
            IsPrimitiveRoot ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
              (Monoid.exponent G)).autToPow ℚ σ : ZMod (Monoid.exponent G)).val) '' S) ρ := by
  classical
  let ζL : IntermediateField.adjoin ℚ {ζ} :=
    ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL (Monoid.exponent G) := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  let u : (ZMod (Monoid.exponent G))ˣ := hζL.autToPow ℚ σ
  let j : ℕ := (u : ZMod (Monoid.exponent G)).val
  have hχL : ∀ g : G, ρ.character g ∈ IntermediateField.adjoin ℚ {ζ} := fun g ↦
    Representation.char_mem_of_forall_pow_eq_one_mem ρ (IsAlgClosed.splits _)
      (Monoid.pow_exponent_eq_one g) (A := (IntermediateField.adjoin ℚ {ζ}).toSubring)
      (fun μ hμ ↦ hζ.mem_adjoin_of_pow_eq_one hμ)
  have hval_eq : (⟨SimpleGraph.normalCayleyCharVal S ρ, hval⟩ : IntermediateField.adjoin ℚ {ζ}) =
      (∑ g ∈ Finset.univ.filter (· ∈ S),
          (⟨ρ.character g, hχL g⟩ : IntermediateField.adjoin ℚ {ζ})) /
        (Module.finrank ℂ V : IntermediateField.adjoin ℚ {ζ}) := by
    apply Subtype.ext
    change SimpleGraph.normalCayleyCharVal S ρ = _
    rw [SimpleGraph.normalCayleyCharVal_eq_sum_div_finrank]; push_cast; rfl
  have hmap := congrArg (fun x : IntermediateField.adjoin ℚ {ζ} ↦ (σ x : ℂ)) hval_eq
  rw [map_div₀, map_sum, map_natCast] at hmap; push_cast at hmap
  have hsum_map : ∑ g ∈ Finset.univ.filter (· ∈ S), (σ ⟨ρ.character g, hχL g⟩ : ℂ) =
      ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character (g ^ j) :=
    Finset.sum_congr rfl fun g _ ↦ map_char_in_cyclotomic ρ hζ σ g (hχL g)
  let φ : Equiv.Perm G := Group.unitPowPerm Monoid.pow_exponent_eq_one u
  have hsum_bij : ∑ g ∈ Finset.univ.filter (· ∈ S), ρ.character (g ^ j) =
      ∑ h ∈ Finset.univ.filter (· ∈ (fun g : G ↦ g ^ j) '' S), ρ.character h := by
    refine Finset.sum_bij (fun g _ ↦ φ g) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_ (fun _ _ ↦ rfl)
    · intro g hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, (Finset.mem_filter.mp hg).2, rfl⟩⟩
    · intro h hh
      obtain ⟨g, hgS, rfl⟩ := (Finset.mem_filter.mp hh).2
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgS⟩, rfl⟩
  rw [hmap, hsum_map, hsum_bij, ← SimpleGraph.normalCayleyCharVal_eq_sum_div_finrank]

private noncomputable def normalSetClassFunc {S : Set G} (hS : Group.IsNormalSet S) :
    TauCeti.ClassFunction ℂ G :=
  ⟨S.indicator 1, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by
    classical simp only [Set.indicator_apply, Pi.one_apply, hS.conj_mem_iff]⟩

private lemma eq_of_forall_normalCayleyCharVal_eq {S₁ S₂ : Set G}
    (hS₁ : Group.IsNormalSet S₁) (hS₂ : Group.IsNormalSet S₂)
    (heq : ∀ i : Fin (Nat.card (ConjClasses G)),
      SimpleGraph.normalCayleyCharVal S₁ (TauCeti.irreducibleRepresentation ℂ (G := G) i) =
        SimpleGraph.normalCayleyCharVal S₂ (TauCeti.irreducibleRepresentation ℂ (G := G) i)) :
    S₁ = S₂ := by
  classical
  let f₁ : TauCeti.ClassFunction ℂ G := TauCeti.ClassFunction.invMap (normalSetClassFunc hS₁)
  let f₂ : TauCeti.ClassFunction ℂ G := TauCeti.ClassFunction.invMap (normalSetClassFunc hS₂)
  have hpair_formula : ∀ (T : Set G) (hT : Group.IsNormalSet T)
      (i : Fin (Nat.card (ConjClasses G))),
      TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i))
          (TauCeti.ClassFunction.invMap (normalSetClassFunc hT)) =
        (Nat.card G : ℂ)⁻¹ *
          ((TauCeti.characterDegree ℂ (G := G) i : ℂ) *
            SimpleGraph.normalCayleyCharVal T
              (TauCeti.irreducibleRepresentation ℂ (G := G) i)) := by
    intro T hT i
    let ρ := TauCeti.irreducibleRepresentation ℂ (G := G) i
    have hdeg_ne : (TauCeti.characterDegree ℂ (G := G) i : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
    have hchar1 : ρ.character 1 = (TauCeti.characterDegree ℂ (G := G) i : ℂ) := by
      rw [TauCeti.character_irreducibleRepresentation, TauCeti.irreducibleCharacter_one]
    have hsum : ∑ g : G, ρ.character g *
          (TauCeti.ClassFunction.invMap (normalSetClassFunc hT)).1 g⁻¹ =
        ∑ g ∈ Finset.univ.filter (· ∈ T), ρ.character g := by
      simp only [TauCeti.ClassFunction.invMap_apply, inv_inv, normalSetClassFunc,
        Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
      exact (Finset.sum_filter (s := Finset.univ) (p := (· ∈ T)) (f := ρ.character)).symm
    rw [TauCeti.ClassFunction.characterPairing_apply]
    simp only [TauCeti.ClassFunction.ofCharacter_apply]
    rw [hsum, SimpleGraph.normalCayleyCharVal_def, hchar1, mul_div_cancel₀ _ hdeg_ne]
  have hpair_eq : ∀ i : Fin (Nat.card (ConjClasses G)),
      TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i)) f₁ =
        TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i))
          f₂ := fun i ↦ by rw [hpair_formula S₁ hS₁ i, hpair_formula S₂ hS₂ i, heq i]
  have hf_eq : f₁ = f₂ :=
    TauCeti.ClassFunction.eq_of_forall_characterPairing_ofCharacter_eq
      (TauCeti.irreducibleRepresentation ℂ (G := G))
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (by simp) hpair_eq
  have hind_eq : normalSetClassFunc hS₁ = normalSetClassFunc hS₂ :=
    (TauCeti.ClassFunction.invMap_invMap _).symm.trans
      ((congrArg TauCeti.ClassFunction.invMap hf_eq).trans (TauCeti.ClassFunction.invMap_invMap _))
  ext g
  have hg := congrFun (congrArg Subtype.val hind_eq) g
  simp only [normalSetClassFunc, Set.indicator_apply, Pi.one_apply] at hg
  by_cases hg1 : g ∈ S₁ <;> by_cases hg2 : g ∈ S₂ <;> simp_all

/-- **Cyclotomic Galois fixing-subgroup theorem for normal Cayley digraphs**: for any finite group
`G`, normal subset `S : Set G`, primitive `Monoid.exponent G`-th root of unity `ζ ∈ ℂ`, and
cyclotomic automorphism `σ` of `ℚ(ζ)`, `σ` fixes `Digraph.rightCayleySplittingField G S` pointwise
if and only if `autToPow ℚ σ ∈ Group.powerStabilizer G S`. -/
theorem forall_mem_rightCayleySplittingField_apply_eq_iff_mem_powerStabilizer
    {S : Set G} (hConj : Group.IsNormalSet S) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent G))
    (σ : IntermediateField.adjoin ℚ {ζ} ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ζ}) :
    (∀ x : IntermediateField.adjoin ℚ {ζ},
        (x : ℂ) ∈ rightCayleySplittingField G S → σ x = x) ↔
      (IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ :
        IsPrimitiveRoot ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
          (Monoid.exponent G)).autToPow ℚ σ ∈ Group.powerStabilizer G S := by
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL (Monoid.exponent G) := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  let u : (ZMod (Monoid.exponent G))ˣ := hζL.autToPow ℚ σ
  let j : ℕ := (u : ZMod (Monoid.exponent G)).val
  have hvalL : ∀ i : Fin (Nat.card (ConjClasses G)),
      SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i) ∈ L :=
    fun i ↦ normalCayleyCharVal_mem_cyclotomic S
      (TauCeti.irreducibleRepresentation ℂ (G := G) i) hζ
  have hSF_le : rightCayleySplittingField G S ≤ L := by
    rw [rightCayleySplittingField_eq_adjoin_range hConj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩; exact hvalL i
  let E : IntermediateField ℚ L := IntermediateField.restrict hSF_le
  have hE_eq : E = IntermediateField.adjoin ℚ
      (Set.range fun i : Fin (Nat.card (ConjClasses G)) ↦
        (⟨SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i),
          hvalL i⟩ : L)) := by
    apply IntermediateField.lift_injective L
    rw [IntermediateField.lift_restrict, rightCayleySplittingField_eq_adjoin_range hConj,
      IntermediateField.lift_adjoin]
    congr 1; ext z; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  have hfix_iff : (∀ x : L, (x : ℂ) ∈ rightCayleySplittingField G S → σ x = x) ↔
      ∀ i : Fin (Nat.card (ConjClasses G)),
        σ ⟨SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i),
          hvalL i⟩ =
          ⟨SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i),
            hvalL i⟩ := by
    have hmem : ∀ x : L, (x : ℂ) ∈ rightCayleySplittingField G S ↔ x ∈ E :=
      fun x ↦ (IntermediateField.mem_restrict hSF_le x).symm
    simp_rw [hmem, hE_eq]
    simpa [Set.forall_mem_range] using
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ
        (S := Set.range fun i : Fin (Nat.card (ConjClasses G)) ↦
          (⟨SimpleGraph.normalCayleyCharVal S (TauCeti.irreducibleRepresentation ℂ (G := G) i),
            hvalL i⟩ : L)) σ)
  rw [hfix_iff, Group.mem_powerStabilizer_iff]
  constructor
  · intro hfix
    have hval_eq : ∀ i : Fin (Nat.card (ConjClasses G)),
        SimpleGraph.normalCayleyCharVal ((fun g : G ↦ g ^ j) '' S)
          (TauCeti.irreducibleRepresentation ℂ (G := G) i) =
          SimpleGraph.normalCayleyCharVal S
            (TauCeti.irreducibleRepresentation ℂ (G := G) i) := fun i ↦ by
      rw [← map_normalCayleyCharVal_eq_image_pow S
        (TauCeti.irreducibleRepresentation ℂ (G := G) i) hζ σ (hvalL i), hfix i]
    exact eq_of_forall_normalCayleyCharVal_eq (hConj.image_pow j) hConj hval_eq
  · intro hSu i; apply Subtype.ext
    rw [map_normalCayleyCharVal_eq_image_pow S
      (TauCeti.irreducibleRepresentation ℂ (G := G) i) hζ σ (hvalL i), hSu]

/-- **Wang–Arezoomand–Feng algebraic-degree product identity**: for any finite group `G` and normal
subset `S : Set G`, `Module.finrank ℚ (Digraph.rightCayleySplittingField G S) *
Nat.card (Group.powerStabilizer G S) = (Monoid.exponent G).totient`. -/
theorem finrank_rightCayleySplittingField_mul_card_powerStabilizer {S : Set G}
    (hConj : Group.IsNormalSet S) :
    Module.finrank ℚ (rightCayleySplittingField G S) *
        Nat.card (Group.powerStabilizer G S) =
      (Monoid.exponent G).totient := by
  let m : ℕ := Monoid.exponent G
  have hm_ne : m ≠ 0 := Monoid.exponent_ne_zero_of_finite
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_ne
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have _ : IsCyclotomicExtension {m} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ ℂ L hζ).2 rfl
  have _ : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {m} ℚ L
  have _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois {m} ℚ L
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hm_ne)
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL m := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  let φ : (L ≃ₐ[ℚ] L) ≃* (ZMod m)ˣ := IsCyclotomicExtension.autEquivPow L hirr
  have hφ_eq : ∀ σ : L ≃ₐ[ℚ] L, φ σ = hζL.autToPow ℚ σ := fun σ ↦ by
    have h1 : σ ζL = ζL ^ (φ σ : ZMod m).val :=
      IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr σ hζL.pow_eq_one
    have h2 : σ ζL = ζL ^ (hζL.autToPow ℚ σ : ZMod m).val := (hζL.autToPow_spec ℚ σ).symm
    exact Units.ext (ZMod.val_injective m
      (hζL.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h1.symm.trans h2)))
  have hSF_le : rightCayleySplittingField G S ≤ L := rightCayleySplittingField_le_cyclotomic hConj
  let E : IntermediateField ℚ L := IntermediateField.restrict hSF_le
  have hmem : ∀ x : L, x ∈ E ↔ (x : ℂ) ∈ rightCayleySplittingField G S :=
    IntermediateField.mem_restrict hSF_le
  have hfix : E.fixingSubgroup = (Group.powerStabilizer G S).comap φ.toMonoidHom := by
    ext σ; rw [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_comap]
    change (∀ x, x ∈ E → σ x = x) ↔ φ σ ∈ Group.powerStabilizer G S
    simp_rw [hmem, hφ_eq σ]
    exact forall_mem_rightCayleySplittingField_apply_eq_iff_mem_powerStabilizer hConj hζ σ
  have hcard_eq : Nat.card E.fixingSubgroup = Nat.card (Group.powerStabilizer G S) := by
    rw [hfix]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨φ x.1, x.2⟩
        invFun := fun y ↦ ⟨φ.symm y.1, by
          rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, φ.apply_symm_apply]; exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  have hfin_SF : Module.finrank ℚ (rightCayleySplittingField G S) = Module.finrank ℚ E :=
    (IntermediateField.restrictAlgEquiv hSF_le).toLinearEquiv.finrank_eq
  rw [hfin_SF, ← hcard_eq, IsGalois.card_fixingSubgroup_eq_finrank E,
    Module.finrank_mul_finrank ℚ E L, IsCyclotomicExtension.finrank L hirr]

/-- **Wang–Arezoomand–Feng Corollary 3.10**: for any finite group `G` and normal subset `S : Set G`,
`Module.finrank ℚ (Digraph.rightCayleySplittingField G S) =
(Monoid.exponent G).totient / Nat.card (Group.powerStabilizer G S)`. -/
theorem finrank_rightCayleySplittingField_eq_totient_exponent_div {S : Set G}
    (hConj : Group.IsNormalSet S) :
    Module.finrank ℚ (rightCayleySplittingField G S) =
      (Monoid.exponent G).totient / Nat.card (Group.powerStabilizer G S) :=
  Nat.eq_div_of_mul_eq_left Nat.card_pos.ne'
    (finrank_rightCayleySplittingField_mul_card_powerStabilizer hConj)

/-- **Normal Cayley order-stabilizer degree formula**: for any finite group `G` and normal subset
`S : Set G`, `Module.finrank ℚ (Digraph.rightCayleySplittingField G S) =
(Fintype.card G).totient / Nat.card (Group.orderPowerStabilizer G S)`. -/
theorem finrank_rightCayleySplittingField_eq_totient_card_div {S : Set G}
    (hConj : Group.IsNormalSet S) :
    Module.finrank ℚ (rightCayleySplittingField G S) =
      (Fintype.card G).totient / Nat.card (Group.orderPowerStabilizer G S) := by
  rw [finrank_rightCayleySplittingField_eq_totient_exponent_div hConj,
    ← Group.totient_card_div_orderPowerStabilizer_eq]

/-- Product form of `Digraph.finrank_rightCayleySplittingField_eq_totient_card_div`. -/
theorem finrank_rightCayleySplittingField_mul_card_orderPowerStabilizer {S : Set G}
    (hConj : Group.IsNormalSet S) :
    Module.finrank ℚ (rightCayleySplittingField G S) *
        Nat.card (Group.orderPowerStabilizer G S) =
      (Fintype.card G).totient := by
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  rw [finrank_rightCayleySplittingField_eq_totient_card_div hConj,
    ZMod.totient_div_card_eq_index, mul_comm]
  have hc := (Group.orderPowerStabilizer G S).card_mul_index
  rwa [Nat.card_eq_fintype_card (α := (ZMod (Fintype.card G))ˣ),
    ZMod.card_units_eq_totient] at hc

/-- `Nat.card (Group.orderPowerStabilizer G S) ∣ (Fintype.card G).totient` for normal `S`. -/
theorem card_orderPowerStabilizer_dvd_totient_card {S : Set G} (hConj : Group.IsNormalSet S) :
    Nat.card (Group.orderPowerStabilizer G S) ∣ (Fintype.card G).totient :=
  ⟨Module.finrank ℚ (rightCayleySplittingField G S),
    ((mul_comm _ _).trans
      (finrank_rightCayleySplittingField_mul_card_orderPowerStabilizer hConj)).symm⟩

/-- Direct `[DecidableEq G]` form of `finrank_rightCayleySplittingField_eq_totient_exponent_div`.
-/
theorem finrank_adjoin_rootSet_rightCayley_eq_totient_exponent_div [DecidableEq G] {S : Set G}
    (hConj : Group.IsNormalSet S) :
    Module.finrank ℚ
        (IntermediateField.adjoin ℚ (((rightCayley G S).adjMatrix ℚ).charpoly.rootSet ℂ)) =
      (Monoid.exponent G).totient / Nat.card (Group.powerStabilizer G S) := by
  rw [← rightCayleySplittingField_eq_adjoin,
    finrank_rightCayleySplittingField_eq_totient_exponent_div hConj]

/-- Direct `[DecidableEq G]` form of `finrank_rightCayleySplittingField_eq_totient_card_div`. -/
theorem finrank_adjoin_rootSet_rightCayley_eq_totient_card_div [DecidableEq G] {S : Set G}
    (hConj : Group.IsNormalSet S) :
    Module.finrank ℚ
        (IntermediateField.adjoin ℚ (((rightCayley G S).adjMatrix ℚ).charpoly.rootSet ℂ)) =
      (Fintype.card G).totient / Nat.card (Group.orderPowerStabilizer G S) := by
  rw [← rightCayleySplittingField_eq_adjoin,
    finrank_rightCayleySplittingField_eq_totient_card_div hConj]

end CyclotomicDegree

/-- `Nat.card (Group.powerStabilizer G S) ∣ (Monoid.exponent G).totient` for normal `S`. -/
theorem card_powerStabilizer_dvd_totient_exponent {G : Type*} [Group G] [Finite G] {S : Set G}
    (hConj : Group.IsNormalSet S) :
    Nat.card (Group.powerStabilizer G S) ∣ (Monoid.exponent G).totient := by
  let _ : Fintype G := Fintype.ofFinite G
  exact ⟨Module.finrank ℚ (rightCayleySplittingField G S),
    ((mul_comm _ _).trans
      (finrank_rightCayleySplittingField_mul_card_powerStabilizer hConj)).symm⟩

section AbelianDegree

variable {G : Type*} [CommGroup G] [Fintype G]

/-- **Lu–Mönius Theorem 1**: for any finite abelian group `G` and arbitrary subset `S : Set G`,
`Module.finrank ℚ (Digraph.rightCayleySplittingField G S) =
(Fintype.card G).totient / Nat.card (Group.orderPowerStabilizer G S)`. -/
theorem finrank_rightCayleySplittingField_abelian_eq_totient_card_div (S : Set G) :
    Module.finrank ℚ (rightCayleySplittingField G S) =
      (Fintype.card G).totient / Nat.card (Group.orderPowerStabilizer G S) :=
  finrank_rightCayleySplittingField_eq_totient_card_div (Group.isNormalSet_of_commGroup S)

/-- Exponent form of Lu–Mönius Theorem 1 for any finite abelian group `G` and subset `S : Set G`.
-/
theorem finrank_rightCayleySplittingField_abelian_eq_totient_exponent_div (S : Set G) :
    Module.finrank ℚ (rightCayleySplittingField G S) =
      (Monoid.exponent G).totient / Nat.card (Group.powerStabilizer G S) :=
  finrank_rightCayleySplittingField_eq_totient_exponent_div (Group.isNormalSet_of_commGroup S)

end AbelianDegree

end Digraph

/-! ### 5. Generator Equivalence Classes and the Alperin–Peterson Integrality Criterion -/

namespace Group

section GenClass

variable {G : Type*} [Group G]

/-- The **generator equivalence class** `[g] = {h : G | Subgroup.zpowers h = Subgroup.zpowers g}`
of `g : G`, consisting of all elements generating the same cyclic subgroup as `g`. -/
def genClass (g : G) : Set G := {h : G | Subgroup.zpowers h = Subgroup.zpowers g}

/-- Definitional unfolding of `Group.genClass`. -/
lemma genClass_def (g : G) : genClass g = {h : G | Subgroup.zpowers h = Subgroup.zpowers g} := (rfl)

@[simp, grind =] theorem mem_genClass_iff {g h : G} :
    h ∈ genClass g ↔ Subgroup.zpowers h = Subgroup.zpowers g := Iff.rfl

/-- Every group element belongs to its own generator equivalence class. -/
theorem self_mem_genClass (g : G) : g ∈ genClass g := (rfl)

/-- The inverse `g⁻¹` belongs to `Group.genClass g`. -/
theorem inv_mem_genClass (g : G) : g⁻¹ ∈ genClass g := Subgroup.zpowers_inv

@[simp] theorem inv_genClass (g : G) : (genClass g)⁻¹ = genClass g := by
  ext h; rw [Set.mem_inv, mem_genClass_iff, mem_genClass_iff, Subgroup.zpowers_inv]

@[simp] theorem genClass_one : genClass (1 : G) = {1} := by ext h; simp

/-- Elements in the same generator equivalence class have equal order. -/
theorem orderOf_eq_of_mem_genClass {g h : G} (hh : h ∈ genClass g) : orderOf h = orderOf g := by
  rw [← Nat.card_zpowers, hh, Nat.card_zpowers]

/-- Any two generator equivalence classes either coincide or are disjoint. -/
theorem genClass_eq_or_disjoint (g h : G) :
    genClass g = genClass h ∨ Disjoint (genClass g) (genClass h) := by
  by_cases hd : Disjoint (genClass g) (genClass h)
  · exact Or.inr hd
  · obtain ⟨x, hxg, hxh⟩ := Set.not_disjoint_iff.mp hd
    left; ext y; rw [mem_genClass_iff, mem_genClass_iff, ← hxg, ← hxh]

/-- For every `g : G` and `k : ℕ`, `g ^ k ∈ Group.genClass g ↔ Nat.Coprime k (orderOf g)`. -/
theorem pow_mem_genClass_iff_coprime (g : G) (k : ℕ) :
    g ^ k ∈ genClass g ↔ Nat.Coprime k (orderOf g) := by
  rw [mem_genClass_iff]
  by_cases hfin : IsOfFinOrder g
  · constructor
    · intro hz
      have hord : orderOf (g ^ k) = orderOf g := by rw [← Nat.card_zpowers, hz, Nat.card_zpowers]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [pow_zero, orderOf_one] at hord; rw [← hord]; exact Nat.coprime_one_right 0
      · rw [orderOf_pow' g hk0] at hord
        exact (Nat.coprime_iff_gcd_eq_one.mpr
          ((Nat.div_eq_self.mp hord).resolve_left hfin.orderOf_pos.ne')).symm
    · intro hcop
      refine le_antisymm
        (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) k)) ?_
      refine Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨Int.gcdA k (orderOf g), ?_⟩)
      have hbez : (k : ℤ) * Int.gcdA k (orderOf g) +
          (orderOf g : ℤ) * Int.gcdB k (orderOf g) = 1 := by
        simpa [hcop.gcd_eq_one] using (Int.gcd_eq_gcd_ab k (orderOf g)).symm
      have hgdB : g ^ ((orderOf g : ℤ) * Int.gcdB k (orderOf g)) = 1 := by
        rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      calc (g ^ k) ^ Int.gcdA k (orderOf g)
          = g ^ ((k : ℤ) * Int.gcdA k (orderOf g)) := by rw [← zpow_natCast, ← zpow_mul]
        _ = g ^ ((k : ℤ) * Int.gcdA k (orderOf g) +
              (orderOf g : ℤ) * Int.gcdB k (orderOf g)) := by rw [zpow_add, hgdB, mul_one]
        _ = g := by rw [hbez, zpow_one]
  · rw [orderOf_eq_zero hfin, Nat.coprime_zero_right]
    constructor
    · intro hz
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz.symm ▸ Subgroup.mem_zpowers g)
      rw [← zpow_natCast, ← zpow_mul] at hm
      have hzpow : g ^ ((k : ℤ) * m - 1) = 1 := by rw [zpow_sub, zpow_one, hm, mul_inv_cancel]
      have hkm : (k : ℤ) * m - 1 = 0 := by
        by_contra hne
        exact hfin (isOfFinOrder_iff_zpow_eq_one.mpr ⟨(k : ℤ) * m - 1, hne, hzpow⟩)
      have hkm1 : (k : ℤ) * m = 1 := sub_eq_zero.mp hkm
      have hk_dvd : k ∣ 1 := by
        refine ⟨m.natAbs, ?_⟩
        have habs := congrArg Int.natAbs hkm1
        simpa [Int.natAbs_mul] using habs.symm
      exact Nat.eq_one_of_dvd_one hk_dvd
    · rintro rfl; rw [pow_one]

/-- Explicit bijection `(ZMod (orderOf g))ˣ ≃ Group.genClass g` for any element `g : G` of finite
order, sending `u` to `g ^ u.val`. -/
noncomputable def genClassEquivUnitsZMod {g : G} (hg : IsOfFinOrder g) :
    (ZMod (orderOf g))ˣ ≃ genClass g := by
  let d : ℕ := orderOf g
  have hd_pos : 0 < d := hg.orderOf_pos
  let _ : NeZero d := ⟨hd_pos.ne'⟩
  let toGen : (ZMod d)ˣ → genClass g := fun u ↦
    ⟨g ^ (u : ZMod d).val,
      (pow_mem_genClass_iff_coprime g (u : ZMod d).val).mpr (ZMod.val_coe_unit_coprime u)⟩
  have hinj : Function.Injective toGen := fun u₁ u₂ h ↦ by
    have hmod : (u₁ : ZMod d).val ≡ (u₂ : ZMod d).val [MOD d] :=
      pow_eq_pow_iff_modEq.mp (congrArg Subtype.val h)
    rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact Units.ext (ZMod.val_injective d hmod)
  have hsurj : Function.Surjective toGen := by
    rintro ⟨h, hh⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hh.le (Subgroup.mem_zpowers h))
    have hdZ_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
    let r : ℕ := (z % (d : ℤ)).toNat
    have hrZ : (r : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hdZ_pos.ne')
    have hltZ : z % (d : ℤ) < d := Int.emod_lt_of_pos z hdZ_pos
    have hr_lt : r < d := by omega
    have hgd : g ^ (d : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
    have hgr : g ^ r = g ^ z := by
      conv_rhs => rw [← Int.emod_add_mul_ediv z d, zpow_add, zpow_mul, hgd, one_zpow, mul_one,
        ← hrZ, zpow_natCast]
    have hr_cop : Nat.Coprime r d := (pow_mem_genClass_iff_coprime g r).mp (hgr.symm ▸ hh)
    let u : (ZMod d)ˣ := ZMod.unitOfCoprime r hr_cop
    have hu_val : (u : ZMod d).val = r := by
      change ((ZMod.unitOfCoprime r hr_cop : ZMod d)).val = r
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hr_lt]
    exact ⟨u, Subtype.ext (by dsimp [toGen]; rw [hu_val, hgr])⟩
  exact Equiv.ofBijective toGen ⟨hinj, hsurj⟩

/-- For any finite-order element `g : G`, `(Group.genClass g).ncard = (orderOf g).totient`. -/
theorem ncard_genClass_eq_totient_orderOf {g : G} (hg : IsOfFinOrder g) :
    (genClass g).ncard = (orderOf g).totient := by
  let _ : NeZero (orderOf g) := ⟨hg.orderOf_pos.ne'⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (genClassEquivUnitsZMod hg),
    Nat.card_eq_fintype_card (α := (ZMod (orderOf g))ˣ), ZMod.card_units_eq_totient]

/-- In any finite group `G`, `(Group.genClass g).ncard = (orderOf g).totient` for every `g : G`. -/
theorem ncard_genClass_eq_totient_orderOf_of_finite [Finite G] (g : G) :
    (genClass g).ncard = (orderOf g).totient :=
  ncard_genClass_eq_totient_orderOf (isOfFinOrder_of_finite g)

end GenClass

end Group

namespace Digraph

section AlperinPeterson

/-- `Group.powerStabilizer G S = ⊤` if and only if `∀ s ∈ S, Group.genClass s ⊆ S`. -/
theorem powerStabilizer_eq_top_iff_forall_genClass_subset {G : Type*} [Group G] [Finite G]
    (S : Set G) :
    Group.powerStabilizer G S = ⊤ ↔ ∀ s ∈ S, Group.genClass s ⊆ S := by
  let m : ℕ := Monoid.exponent G
  rw [Subgroup.eq_top_iff']
  simp_rw [Group.mem_powerStabilizer_iff_forall]
  constructor
  · intro hall s hs h hh
    have hs_fin : IsOfFinOrder s := isOfFinOrder_of_finite s
    have hd_dvd : orderOf s ∣ m := orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one s)
    let v : (ZMod (orderOf s))ˣ := (Group.genClassEquivUnitsZMod hs_fin).symm ⟨h, hh⟩
    have hv : s ^ (v : ZMod (orderOf s)).val = h :=
      congrArg Subtype.val ((Group.genClassEquivUnitsZMod hs_fin).apply_symm_apply ⟨h, hh⟩)
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd_dvd v
    rw [← hv, ← hu, Group.pow_val_unitsMap_eq hd_dvd (pow_orderOf_eq_one s) u]
    exact hall u s hs
  · intro hgen u s hs
    have hd_dvd : orderOf s ∣ m := orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one s)
    have hcop : Nat.Coprime (u : ZMod m).val (orderOf s) :=
      (ZMod.val_coe_unit_coprime u).coprime_dvd_right hd_dvd
    exact hgen s hs ((Group.pow_mem_genClass_iff_coprime s _).mpr hcop)

variable {G : Type*} [Group G] [Fintype G]

/-- **Alperin–Peterson integrality theorem (degree form)**: for any finite group `G` and normal
subset `S : Set G`, `Module.finrank ℚ (Digraph.rightCayleySplittingField G S) = 1` if and only if
`∀ s ∈ S, Group.genClass s ⊆ S`. -/
theorem finrank_rightCayleySplittingField_eq_one_iff {S : Set G} (hConj : Group.IsNormalSet S) :
    Module.finrank ℚ (rightCayleySplittingField G S) = 1 ↔
      ∀ s ∈ S, Group.genClass s ⊆ S := by
  let m : ℕ := Monoid.exponent G
  have hm_pos : 0 < m := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hmul := finrank_rightCayleySplittingField_mul_card_powerStabilizer hConj
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
  have hcard_units : Nat.card (ZMod m)ˣ = m.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [← powerStabilizer_eq_top_iff_forall_genClass_subset]
  constructor
  · intro h1; rw [h1, one_mul, ← hcard_units] at hmul; exact Subgroup.eq_top_of_card_eq _ hmul
  · intro htop; rw [htop, Subgroup.card_top, hcard_units] at hmul
    exact Nat.eq_of_mul_eq_mul_right htot_pos (hmul.trans (one_mul _).symm)

/-- **Alperin–Peterson integrality theorem (`⊥` intermediate-field form)**. -/
theorem rightCayleySplittingField_eq_bot_iff {S : Set G} (hConj : Group.IsNormalSet S) :
    rightCayleySplittingField G S = ⊥ ↔ ∀ s ∈ S, Group.genClass s ⊆ S := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_rightCayleySplittingField_eq_one_iff hConj]

/-- **Alperin–Peterson integrality theorem (integer-eigenvalue form)**: every complex root of
`((Digraph.rightCayley G S).adjMatrix ℚ).charpoly` is a rational integer iff
`∀ s ∈ S, Group.genClass s ⊆ S`. -/
theorem forall_rootSet_rightCayley_mem_int_iff [DecidableEq G] {S : Set G}
    (hConj : Group.IsNormalSet S) :
    (∀ z ∈ (((rightCayley G S).adjMatrix ℚ).charpoly).rootSet ℂ, ∃ n : ℤ, z = (n : ℂ)) ↔
      ∀ s ∈ S, Group.genClass s ⊆ S := by
  rw [← rightCayleySplittingField_eq_bot_iff hConj, rightCayleySplittingField_eq_adjoin]
  constructor
  · intro hint; rw [IntermediateField.adjoin_eq_bot_iff]; intro z hz
    obtain ⟨n, rfl⟩ := hint z hz; exact ⟨(n : ℚ), by simp⟩
  · intro hbot z hz
    rw [IntermediateField.adjoin_eq_bot_iff] at hbot
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (hbot hz)
    have hmap : (((rightCayley G S).adjMatrix ℤ).charpoly).map (algebraMap ℤ ℚ) =
        ((rightCayley G S).adjMatrix ℚ).charpoly := by
      rw [← Matrix.charpoly_map, map_adjMatrix _ _ (map_zero _) (map_one _)]
    have haevalC : Polynomial.aeval (algebraMap ℚ ℂ q)
        (((rightCayley G S).adjMatrix ℤ).charpoly) = 0 := by
      have hz0 := (Polynomial.mem_rootSet.mp hz).2
      rwa [← hq, ← hmap, Polynomial.aeval_map_algebraMap] at hz0
    have hintC : IsIntegral ℤ (algebraMap ℚ ℂ q) :=
      ⟨((rightCayley G S).adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, haevalC⟩
    have hintQ : IsIntegral ℤ q := hintC.tower_bot (algebraMap ℚ ℂ).injective
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    exact ⟨n, by rw [← hq, ← hn]; simp⟩

end AlperinPeterson

/-! ### 6. Concrete Algebraic-Degree and Non-Abelian Witnesses -/

section Witnesses

private lemma finrank_rightCayleySplittingField_zmod5_eq (S : Set (Multiplicative (ZMod 5))) :
    Module.finrank ℚ (rightCayleySplittingField (Multiplicative (ZMod 5)) S) =
      4 / Nat.card {u : (ZMod 5)ˣ //
        ∀ s ∈ S, Multiplicative.ofAdd ((u : ZMod 5) * Multiplicative.toAdd s) ∈ S} := by
  let G := Multiplicative (ZMod 5)
  have hcardG : Fintype.card G = 5 := by rw [Fintype.card_multiplicative, ZMod.card 5]
  have _ : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  let R := ZMod.ringEquivCongr hcardG
  let e : (ZMod (Fintype.card G))ˣ ≃* (ZMod 5)ˣ := Units.mapEquiv R.toMulEquiv
  have hval : ∀ u : (ZMod (Fintype.card G))ˣ,
      ((u : ZMod (Fintype.card G)).val : ZMod 5) = ((e u : (ZMod 5)ˣ) : ZMod 5) := fun u ↦ by
    change ((u : ZMod (Fintype.card G)).val : ZMod 5) = R (u : ZMod (Fintype.card G))
    conv_rhs => rw [← ZMod.natCast_zmod_val (u : ZMod (Fintype.card G)), map_natCast]
  have hpow : ∀ (u : (ZMod (Fintype.card G))ˣ) (s : G),
      s ^ (u : ZMod (Fintype.card G)).val =
        Multiplicative.ofAdd (((e u : (ZMod 5)ˣ) : ZMod 5) * Multiplicative.toAdd s) := fun u s ↦ by
    rw [← ofAdd_toAdd s, ← ofAdd_nsmul, nsmul_eq_mul, hval u, toAdd_ofAdd]
  let P : (ZMod 5)ˣ → Prop := fun v ↦
    ∀ s ∈ S, Multiplicative.ofAdd ((v : ZMod 5) * Multiplicative.toAdd s) ∈ S
  have hmem : ∀ u : (ZMod (Fintype.card G))ˣ,
      u ∈ Group.orderPowerStabilizer G S ↔ P (e u) := fun u ↦ by
    rw [Group.mem_orderPowerStabilizer_iff_forall]
    exact forall₂_congr fun s _ ↦ by rw [hpow u s]
  have hcardH : Nat.card (Group.orderPowerStabilizer G S) = Nat.card {v : (ZMod 5)ˣ // P v} :=
    Nat.card_congr (Equiv.subtypeEquiv e.toEquiv hmem)
  rw [finrank_rightCayleySplittingField_abelian_eq_totient_card_div, hcardH, hcardG]; rfl

/-- Symmetric $5$-cycle witness on `Multiplicative (ZMod 5)`: `S = {ofAdd 1, ofAdd 4}` has
algebraic degree `2`. -/
theorem finrank_rightCayleySplittingField_zmod5_pair :
    Module.finrank ℚ
      (rightCayleySplittingField (Multiplicative (ZMod 5))
        {Multiplicative.ofAdd 1, Multiplicative.ofAdd 4}) = 2 := by
  rw [finrank_rightCayleySplittingField_zmod5_eq]
  let P : (ZMod 5)ˣ → Prop := fun u ↦ ((u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4) ∧
    ((u : ZMod 5) * 4 = 1 ∨ (u : ZMod 5) * 4 = 4)
  have heq : Nat.card {u : (ZMod 5)ˣ //
      ∀ s ∈ ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 4} : Set (Multiplicative (ZMod 5))),
        Multiplicative.ofAdd ((u : ZMod 5) * Multiplicative.toAdd s) ∈
          ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 4} : Set (Multiplicative (ZMod 5)))} =
      Nat.card {u : (ZMod 5)ˣ // P u} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
        toAdd_ofAdd, mul_one, Multiplicative.ofAdd.injective.eq_iff, P])
  rw [heq, Nat.card_eq_fintype_card]; decide

/-- Complete loopless witness on `Multiplicative (ZMod 5)`:
`S = {ofAdd 1, ofAdd 2, ofAdd 3, ofAdd 4}` has algebraic degree `1`. -/
theorem finrank_rightCayleySplittingField_zmod5_four :
    Module.finrank ℚ
      (rightCayleySplittingField (Multiplicative (ZMod 5))
        {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
          Multiplicative.ofAdd 3, Multiplicative.ofAdd 4}) = 1 := by
  let S : Set (Multiplicative (ZMod 5)) :=
    {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
      Multiplicative.ofAdd 3, Multiplicative.ofAdd 4}
  rw [finrank_rightCayleySplittingField_zmod5_eq]
  have hall : ∀ u : (ZMod 5)ˣ,
      ∀ s ∈ S, Multiplicative.ofAdd ((u : ZMod 5) * Multiplicative.toAdd s) ∈ S := fun u s hs ↦ by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff,
      Multiplicative.ofAdd.injective.eq_iff] at hs ⊢
    fin_cases u <;> rcases hs with rfl | rfl | rfl | rfl <;> decide
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card]; decide

/-- Non-symmetric directed $5$-cycle witness on `Multiplicative (ZMod 5)`: `S = {ofAdd 1}` is not
inverse-closed (`S⁻¹ ≠ S`) and has algebraic degree `4`. -/
theorem finrank_rightCayleySplittingField_zmod5_singleton :
    ({Multiplicative.ofAdd (1 : ZMod 5)} : Set (Multiplicative (ZMod 5)))⁻¹ ≠
        {Multiplicative.ofAdd (1 : ZMod 5)} ∧
      Module.finrank ℚ
        (rightCayleySplittingField (Multiplicative (ZMod 5)) {Multiplicative.ofAdd 1}) = 4 := by
  refine ⟨fun hsymm ↦ ?_, ?_⟩
  · have hmem : (Multiplicative.ofAdd (1 : ZMod 5))⁻¹ ∈
        ({Multiplicative.ofAdd (1 : ZMod 5)} : Set (Multiplicative (ZMod 5)))⁻¹ :=
      Set.inv_mem_inv.mpr (Set.mem_singleton _)
    rw [hsymm, Set.mem_singleton_iff, ← ofAdd_neg, Multiplicative.ofAdd.injective.eq_iff] at hmem
    exact absurd hmem (by decide)
  · rw [finrank_rightCayleySplittingField_zmod5_eq]
    have heq : Nat.card {u : (ZMod 5)ˣ //
        ∀ s ∈ ({Multiplicative.ofAdd 1} : Set (Multiplicative (ZMod 5))),
          Multiplicative.ofAdd ((u : ZMod 5) * Multiplicative.toAdd s) ∈
            ({Multiplicative.ofAdd 1} : Set (Multiplicative (ZMod 5)))} =
        Nat.card {u : (ZMod 5)ˣ // (u : ZMod 5) = 1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ by
        simp only [Set.mem_singleton_iff, forall_eq, toAdd_ofAdd, mul_one,
          Multiplicative.ofAdd.injective.eq_iff])
    rw [heq, Nat.card_eq_fintype_card]; decide

/-- Non-abelian normal witness on `DihedralGroup 3`: `{r 1, r 2}` is normal in `DihedralGroup 3`
and has algebraic degree `1`. -/
theorem finrank_rightCayleySplittingField_dihedral3_rotations :
    Group.IsNormalSet ({DihedralGroup.r 1, DihedralGroup.r 2} : Set (DihedralGroup 3)) ∧
      Module.finrank ℚ
        (rightCayleySplittingField (DihedralGroup 3)
          {DihedralGroup.r 1, DihedralGroup.r 2}) = 1 := by
  let S : Set (DihedralGroup 3) := {DihedralGroup.r 1, DihedralGroup.r 2}
  have hnorm : Group.IsNormalSet S := by
    rw [Group.isNormalSet_iff]; intro s hs t
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
    rcases t with i | i <;> fin_cases i <;> rcases hs with rfl | rfl <;> decide
  refine ⟨hnorm, (finrank_rightCayleySplittingField_eq_one_iff hnorm).mpr ?_⟩
  intro s hs h hh; rw [Group.mem_genClass_iff] at hh
  have h1not : (1 : DihedralGroup 3) ≠ h := by
    rintro rfl; rw [Subgroup.zpowers_one_eq_bot, eq_comm, Subgroup.zpowers_eq_bot] at hh
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> exact absurd hh (by decide)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hh ▸ Subgroup.mem_zpowers h)
  have hs3 : s ^ (3 : ℤ) = 1 := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> decide
  have hmod : s ^ k = s ^ (k % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 3, zpow_add, zpow_mul, hs3, one_zpow, mul_one]
  rw [hmod] at h1not ⊢
  have hk_range : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk_range with hk0 | hk1 | hk2
  · rw [hk0, zpow_zero] at h1not; exact (h1not rfl).elim
  · rw [hk1, zpow_one]; exact hs
  · rw [hk2]
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
    rcases hs with rfl | rfl <;> decide

end Witnesses

end Digraph

namespace Group

/-- Non-normal separation witness on `DihedralGroup 3`: `{sr 0}` is not normal in
`DihedralGroup 3`. -/
theorem not_isNormalSet_dihedral3_sr_zero :
    ¬ IsNormalSet ({DihedralGroup.sr 0} : Set (DihedralGroup 3)) := by
  intro h
  have hconj := h (DihedralGroup.sr 0) (Set.mem_singleton _) (DihedralGroup.r 1)
  rw [Set.mem_singleton_iff] at hconj
  exact absurd hconj (by decide)

end Group
