module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyBruhat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Triangular
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.Basic
public import TauCeti.LinearAlgebra.RootSystem.LongestElement

/-!
# Universal Big Cell of a Chevalley Group Scheme

For a Chevalley datum `D` of valid Dynkin type `t`, this module establishes the scheme-theoretic
identification of the principal open big cell `D.BigCellLoc ≃ₐ[ℤ] BigCellRing t ℤ` and
deduces universal big-cell factorization over every commutative ring `A`:

1. **Weight-space ranking** (`D.weightRankEquiv`, `D.weightRankFun`) refining the opposite of
   `t.weightDegree ht`, making `D.positivePoints A` block upper unitriangular and
   `D.negativePoints A` block lower unitriangular.
2. **Longest Weyl element** (`t.longestWeylElement ht`) in the Weyl group of
   `t.simplyConnectedRootDatum ht` and the big-cell membership criterion
   `D.mem_bigCell_of_isUnit_leading_minors` over fields.
3. **Hopf-ideal identification** (`D.definingIdeal_toIdeal_eq_ker_bigCellAmbientHom`): the kernel
   of evaluation at the universal big-cell point `D.gBig ℤ` equals `D.definingIdeal.toIdeal`, so
   `D.coordRing` embeds into the integral domain `BigCellRing t ℤ` and is a `CharZero` domain.
4. **Universal big-cell isomorphism** (`D.bigCellLocEquiv`): inverting the leading-minor product
   `Δ` yields `D.BigCellLoc ≃ₐ[ℤ] BigCellRing t ℤ`, hence unique factorization
   `g = uNeg * D.torusPoints A s * uPos` over every commutative ring `A` whenever the leading
   weight-block minors of `g ∈ D.points A` are units.
-/

public section

open CategoryTheory Multiplicative OrderDual WithConv
open scoped TensorProduct

namespace TauCeti.DynkinType

universe v v'

/-! ### Part 1: Longest Weyl element of `t.simplyConnectedRootDatum ht` -/

section LongestWeyl

variable (t : DynkinType) (ht : t.Valid)

/-- A word in `Fin t.rank` spelling the longest element of the rational root system. -/
noncomputable def longestWeylWord : List (Fin t.rank) :=
  ((TauCeti.isLeast_ncard_posRoots_longestElement
      (t.rationalRootSystem ht) (t.rationalBase ht)).1.choose).map
    (t.simpleSupportEquiv ht).symm

/-- The longest element of `(t.simplyConnectedRootDatum ht).weylGroup`. -/
noncomputable def longestWeylElement : (t.simplyConnectedRootDatum ht).weylGroup :=
  t.geckWeylWordProd ht (t.longestWeylWord ht)

theorem weylGroupToPerm_longestWeylElement :
    (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.longestWeylElement ht) =
      (t.rationalRootSystem ht).weylGroupToPerm
        (TauCeti.longestElement (t.rationalRootSystem ht) (t.rationalBase ht)) := by
  let hspec := (TauCeti.isLeast_ncard_posRoots_longestElement
    (t.rationalRootSystem ht) (t.rationalBase ht)).1.choose_spec
  let l := (TauCeti.isLeast_ncard_posRoots_longestElement
    (t.rationalRootSystem ht) (t.rationalBase ht)).1.choose
  have hword (m : List (t.rationalBase ht).support) :
      (t.simplyConnectedRootDatum ht).weylGroupToPerm
          (t.geckWeylWordProd ht (m.map (t.simpleSupportEquiv ht).symm)) =
        (t.rationalRootSystem ht).weylGroupToPerm
          (TauCeti.wordProd (t.rationalRootSystem ht) (t.rationalBase ht) m) := by
    induction m with
    | nil =>
      simp [t.geckWeylWordProd_nil ht, TauCeti.wordProd_nil]
    | cons a m ih =>
      simp only [List.map_cons, t.geckWeylWordProd_cons ht, TauCeti.wordProd_cons, map_mul]
      rw [ih]
      congr 1
      have ha : t.simpleIndex ht ((t.simpleSupportEquiv ht).symm a) = (a : Fin t.numRoots) := by
        rw [← t.coe_simpleSupportEquiv ht, Equiv.apply_symm_apply]
      ext j
      rw [RootPairing.weylGroupToPerm_ofIdx_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
        t.reflectionPerm_rationalRootSystem ht, ha]
  simpa [longestWeylElement, longestWeylWord, l, hspec.1] using hword l

theorem weylGroupToPerm_longestWeylElement_mem_negRoots {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.longestWeylElement ht) γ ∈
      negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [t.weylGroupToPerm_longestWeylElement ht]
  exact TauCeti.mapsTo_posRoots_negRoots_longestElement
    (t.rationalRootSystem ht) (t.rationalBase ht) hγ

end LongestWeyl

namespace ChevalleyDatum

/-! ### Part 2: Defining Hopf ideal, coordinate ring, and weight-space block ranking -/

section DefiningIdealAndRanking

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The defining Hopf ideal of `D` inside `GeneralLinear.coordinateHopfAlgebra ℤ D.dim`. -/
noncomputable abbrev definingIdeal :
    HopfIdeal ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :=
  UniversalEnvelopingAlgebra.kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator
    (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight

/-- The coordinate Hopf algebra `𝒪(G_D) = 𝒪(GL_n) ⧸ I_D` of the Chevalley group of `D`. -/
noncomputable abbrev coordRing : _root_.CommHopfAlgCat.{0} ℤ :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) D.definingIdeal

/-- Injective key ordering the distinct weights of `D` by decreasing `t.weightDegree ht` first. -/
noncomputable def weightKey (w : Set.range D.weight) : OrderDual ℚ ×ₗ Fin D.dim :=
  toLex (OrderDual.toDual (t.weightDegree ht w.1), w.2.choose)

theorem weightKey_injective : Function.Injective D.weightKey := by
  intro w₁ w₂ h
  have h2 : w₁.2.choose = w₂.2.choose :=
    congrArg (fun p : OrderDual ℚ ×ₗ Fin D.dim => (ofLex p).2) h
  apply Subtype.ext
  rw [← w₁.2.choose_spec, ← w₂.2.choose_spec, h2]

/-- The linearly ordered index type of distinct weight blocks of `D`. -/
noncomputable abbrev WeightRank := Set.range D.weightKey

/-- Equivalence between `Set.range D.weight` and the linearly ordered weight-block ranks. -/
noncomputable def weightRankEquiv : Set.range D.weight ≃ D.WeightRank :=
  Equiv.ofInjective D.weightKey D.weightKey_injective

/-- The weight-block rank of basis index `j : Fin D.dim`. -/
noncomputable def weightRankFun (j : Fin D.dim) : D.WeightRank :=
  D.weightRankEquiv ⟨D.weight j, Set.mem_range_self j⟩

@[simp]
theorem weightRankFun_eq_iff (i j : Fin D.dim) :
    D.weightRankFun i = D.weightRankFun j ↔ D.weight i = D.weight j := by
  simp only [weightRankFun, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]

theorem weightDegree_ge_of_weightRankFun_le {i j : Fin D.dim}
    (h : D.weightRankFun i ≤ D.weightRankFun j) :
    t.weightDegree ht (D.weight j) ≤ t.weightDegree ht (D.weight i) := by
  have hlex : D.weightKey ⟨D.weight i, Set.mem_range_self i⟩ ≤
      D.weightKey ⟨D.weight j, Set.mem_range_self j⟩ := h
  rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt (OrderDual.toDual_lt_toDual.mp hlt)
  · exact le_of_eq (OrderDual.toDual.injective heq).symm

theorem positivePoints_blockUnitriangular (A : Type v) [CommRing A]
    {g : D.points A} (hg : g ∈ D.positivePoints A) :
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockUnitriangular D.weightRankFun := by
  refine Matrix.blockUnitriangular_iff.mpr ⟨?_, ?_⟩
  · intro r c hlt
    have hdeg := D.weightDegree_ge_of_weightRankFun_le (le_of_lt hlt)
    have hne : r ≠ c := fun h => ne_of_lt hlt (by rw [h])
    rw [D.positivePoints_entry_eq_one_of_weightDegree_le A hg r c hdeg, Matrix.one_apply_ne hne]
  · intro r c heq
    have hdeg := D.weightDegree_ge_of_weightRankFun_le (le_of_eq heq.symm)
    exact D.positivePoints_entry_eq_one_of_weightDegree_le A hg r c hdeg

theorem negativePoints_blockUnitriangular_toDual (A : Type v) [CommRing A]
    {g : D.points A} (hg : g ∈ D.negativePoints A) :
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockUnitriangular (toDual ∘ D.weightRankFun) := by
  refine Matrix.blockUnitriangular_iff.mpr ⟨?_, ?_⟩
  · intro r c hlt
    have hlt' : D.weightRankFun r < D.weightRankFun c := OrderDual.toDual_lt_toDual.mp hlt
    have hdeg := D.weightDegree_ge_of_weightRankFun_le (le_of_lt hlt')
    have hne : r ≠ c := fun h => ne_of_lt hlt' (by rw [h])
    rw [D.negativePoints_entry_eq_one_of_weightDegree_ge A hg r c hdeg, Matrix.one_apply_ne hne]
  · intro r c heq
    have heq' : D.weightRankFun r = D.weightRankFun c := OrderDual.toDual.injective heq
    have hdeg := D.weightDegree_ge_of_weightRankFun_le (le_of_eq heq')
    exact D.negativePoints_entry_eq_one_of_weightDegree_ge A hg r c hdeg

private theorem torusPoints_apply_matrix (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ)
    (r c : Fin D.dim) :
    ((D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A) r c =
      if r = c then (torusCharacter s (D.coordinateWeight r) : A) else 0 := by
  rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, diagGL_apply]

theorem torusPoints_blockTriangular (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    ((D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular D.weightRankFun := by
  intro r c hlt
  have hne : r ≠ c := fun h => ne_of_lt hlt (by rw [h])
  simp [hne]

theorem torusPoints_blockTriangular_toDual (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    ((D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular (toDual ∘ D.weightRankFun) := by
  intro r c hlt
  have hne : r ≠ c := fun h => ne_of_lt hlt (by rw [h])
  simp [hne]

theorem borelSubgroup_blockTriangular (A : Type v) [CommRing A]
    {b : D.points A} (hb : b ∈ D.borelSubgroup A) :
    ((b : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular D.weightRankFun := by
  obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff A).mp hb
  exact (D.positivePoints_blockUnitriangular A hu).blockTriangular.mul
    (D.torusPoints_blockTriangular A s)

private theorem weylWordRep_append (A : Type v) [CommRing A] (l₁ l₂ : List (Fin t.rank)) :
    D.weylWordRep A (l₁ ++ l₂) = D.weylWordRep A l₁ * D.weylWordRep A l₂ := by
  induction l₁ with
  | nil => simp
  | cons i l₁ ih => simp [ih, mul_assoc]

/-- Over any field `L`, an element of `D.generatedSubgroup L` whose leading weight-block minors are
all units lies in the big cell `U⁻(L) * T(L) * U⁺(L)`. -/
theorem mem_bigCell_of_isUnit_leading_minors (L : Type v) [Field L]
    {x : D.points L} (hx : x ∈ D.generatedSubgroup L)
    (hmin : ∀ i : Fin D.dim,
      IsUnit (((x : Matrix.GeneralLinearGroup (Fin D.dim) L) :
        Matrix (Fin D.dim) (Fin D.dim) L).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det) :
    ∃ uNeg ∈ D.negativePoints L, ∃ s : Fin t.rank → Lˣ, ∃ uPos ∈ D.positivePoints L,
      x = uNeg * D.torusPoints L s * uPos := by
  let w₀ := t.longestWeylElement ht
  let nw₀ := D.weylRep L w₀
  have hmem : nw₀⁻¹ * x ∈ D.generatedSubgroup L :=
    mul_mem (inv_mem (D.weylRep_mem_generatedSubgroup L w₀)) hx
  obtain ⟨w, b₁, hb₁, b₂, hb₂, hbruhat⟩ :=
    D.exists_bruhat_of_mem_generatedSubgroup L hmem
  obtain ⟨u₁, hu₁P, s₁, rfl⟩ := (D.mem_borelSubgroup_iff L).mp hb₁
  have hconj_u₁ : nw₀ * u₁ * nw₀⁻¹ ∈ D.negativePoints L := by
    have hle : D.positivePoints L ≤
        Subgroup.comap (MulAut.conj nw₀).toMonoidHom (D.negativePoints L) := by
      rw [D.positivePoints_le_iff]
      intro γ hγ v
      change nw₀ * D.rootSubgroupPoints γ L v * nw₀⁻¹ ∈ D.negativePoints L
      rw [← ofAdd_toAdd v]
      obtain ⟨ε, hε⟩ := D.weylRep_conj_rootSubgroupPoints L w₀ γ
      rw [hε]
      exact D.rootSubgroupPoints_mem_negativePoints L
        (t.weylGroupToPerm_longestWeylElement_mem_negRoots ht hγ) _
    simpa [MulAut.conj_apply] using hle hu₁P
  have hconj_t₁ : nw₀ * D.torusPoints L s₁ * nw₀⁻¹ ∈ (D.torusPoints L).range := by
    have hnorm := D.weylSubgroup_le_normalizer_range_torusPoints L
      (D.weylRep_mem_weylSubgroup L w₀)
    simpa using (Subgroup.mem_normalizer_iff.mp hnorm _).mp ⟨s₁, rfl⟩
  obtain ⟨s₁', hs₁'⟩ := hconj_t₁
  let l₀ := Function.surjInv (t.geckWeylWordProd_surjective ht) w₀
  let lw := Function.surjInv (t.geckWeylWordProd_surjective ht) w
  have hprod : D.weylWordRep L (l₀ ++ lw) = nw₀ * D.weylRep L w := by
    simp only [nw₀, l₀, lw, D.weylWordRep_append, D.weylRep_def L w₀, D.weylRep_def L w]
  have hx_eq : x = ((nw₀ * u₁ * nw₀⁻¹) * D.torusPoints L s₁') *
      D.weylWordRep L (l₀ ++ lw) * b₂ := by
    have h1 : x = nw₀ * (u₁ * D.torusPoints L s₁ * D.weylRep L w * b₂) := by
      rw [← hbruhat]; group
    rw [h1, hprod, hs₁']; group
  have hL_tri : (((((nw₀ * u₁ * nw₀⁻¹) * D.torusPoints L s₁' : D.points L) :
      Matrix.GeneralLinearGroup (Fin D.dim) L) :
      Matrix (Fin D.dim) (Fin D.dim) L)).BlockTriangular (toDual ∘ D.weightRankFun) :=
    (D.negativePoints_blockUnitriangular_toDual L hconj_u₁).blockTriangular.mul
      (D.torusPoints_blockTriangular_toDual L s₁')
  have hU_tri : (((b₂ : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
      Matrix (Fin D.dim) (Fin D.dim) L).BlockTriangular D.weightRankFun :=
    D.borelSubgroup_blockTriangular L hb₂
  have hL_det : IsUnit (((((nw₀ * u₁ * nw₀⁻¹) * D.torusPoints L s₁' : D.points L) :
      Matrix.GeneralLinearGroup (Fin D.dim) L) : Matrix (Fin D.dim) (Fin D.dim) L)).det :=
    Matrix.isUnits_det_units _
  have hU_det : IsUnit (((b₂ : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
      Matrix (Fin D.dim) (Fin D.dim) L).det :=
    Matrix.isUnits_det_units _
  have hword_one : t.geckWeylWordProd ht (l₀ ++ lw) = 1 := by
    rw [← D.isUnit_leading_weight_minors_mul_weylWord_mul_iff (l₀ ++ lw) L
      D.weightRankEquiv _ _ hL_tri hU_tri hL_det hU_det]
    intro a
    obtain ⟨⟨_, j, rfl⟩, rfl⟩ := D.weightRankEquiv.surjective a
    have hmat : (((((nw₀ * u₁ * nw₀⁻¹) * D.torusPoints L s₁' : D.points L) :
          Matrix.GeneralLinearGroup (Fin D.dim) L) : Matrix (Fin D.dim) (Fin D.dim) L) *
        ((((l₀ ++ lw).map fun i => D.weylElement (t.simpleIndex ht i) L 1).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) L) : Matrix (Fin D.dim) (Fin D.dim) L) *
        (((b₂ : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
          Matrix (Fin D.dim) (Fin D.dim) L)) =
        ((x : Matrix.GeneralLinearGroup (Fin D.dim) L) : Matrix (Fin D.dim) (Fin D.dim) L) := by
      have hcoe : ((((l₀ ++ lw).map fun i => D.weylElement (t.simpleIndex ht i) L 1).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) L) : Matrix (Fin D.dim) (Fin D.dim) L) =
          ((D.weylWordRep L (l₀ ++ lw) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
            Matrix (Fin D.dim) (Fin D.dim) L) := by
        have hlist (m : List (Fin t.rank)) :
            (m.map fun i => D.weylElement (t.simpleIndex ht i) L 1).prod =
              D.weylWordRep L m := by
          induction m with
          | nil => simp
          | cons i m ih => simp [ih]
        exact congrArg (fun g : D.points L =>
          ((g : Matrix.GeneralLinearGroup (Fin D.dim) L) : Matrix (Fin D.dim) (Fin D.dim) L))
          (hlist (l₀ ++ lw))
      rw [hcoe]
      exact (congrArg (fun g : D.points L =>
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) L) : Matrix (Fin D.dim) (Fin D.dim) L))
        hx_eq).symm
    rw [hmat]
    exact hmin j
  have hproj : D.weylProjection L ⟨D.weylWordRep L (l₀ ++ lw),
      D.weylWordRep_mem_weylSubgroup L _⟩ = 1 := by
    have hmul : (⟨D.weylWordRep L (l₀ ++ lw), D.weylWordRep_mem_weylSubgroup L _⟩ :
        D.weylSubgroup L) =
        ⟨nw₀, D.weylRep_mem_weylSubgroup L w₀⟩ *
          ⟨D.weylRep L w, D.weylRep_mem_weylSubgroup L w⟩ :=
      Subtype.ext (by change D.weylWordRep L (l₀ ++ lw) = nw₀ * D.weylRep L w; exact hprod)
    rw [hmul, map_mul, D.weylProjection_weylRep, D.weylProjection_weylRep]
    simpa [l₀, lw, t.geckWeylWordProd_append ht,
      Function.surjInv_eq (t.geckWeylWordProd_surjective ht)] using hword_one
  obtain ⟨s₂, hs₂⟩ := (D.weylProjection_eq_one_iff_mem_range_torusPoints L _).mp hproj
  obtain ⟨u₂, hu₂P, s₃, rfl⟩ := (D.mem_borelSubgroup_iff L).mp hb₂
  have hu₂_conj :
      (D.torusPoints L s₃)⁻¹ * u₂ * D.torusPoints L s₃ ∈ D.positivePoints L := by
    have hnorm := D.range_torusPoints_le_normalizer_positivePoints L ⟨s₃⁻¹, map_inv _ _⟩
    simpa using (Subgroup.mem_normalizer_iff.mp hnorm u₂).mp hu₂P
  refine ⟨nw₀ * u₁ * nw₀⁻¹, hconj_u₁, s₁' * s₂ * s₃,
    (D.torusPoints L s₃)⁻¹ * u₂ * D.torusPoints L s₃, hu₂_conj, ?_⟩
  have hts₂ : D.weylWordRep L (l₀ ++ lw) = D.torusPoints L s₂ := hs₂.symm
  rw [hx_eq, hts₂]; simp only [map_mul]; group

end DefiningIdealAndRanking

/-! ### Part 3: The universal big-cell coordinate ring `BigCellRing t R` -/

section BigCellRing

variable (t : DynkinType)

/-- The product of the torus variables in `MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R`. -/
noncomputable def bigCellTorusProd (R : Type*) [CommRing R] :
    MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R :=
  ∏ k : Fin t.rank, MvPolynomial.X (.inr k)

/-- The big-cell coordinate ring `R[X_γ (γ ∈ Φ), T_k^{±1}]` over a commutative ring `R`,
defined separately (not as an `abbrev` for `Localization.Away`) so its canonical `ℤ`-algebra
structure is `Ring.toIntAlgebra` with no `OreLocalization.instAlgebra` diamond. -/
def BigCellRing (R : Type*) [CommRing R] : Type _ :=
  Localization.Away (bigCellTorusProd t R)

noncomputable instance instCommRingBigCellRing (R : Type*) [CommRing R] :
    CommRing (BigCellRing t R) :=
  inferInstanceAs (CommRing (Localization.Away (bigCellTorusProd t R)))

noncomputable instance instAlgebraMvPolyBigCellRing (R : Type*) [CommRing R] :
    Algebra (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R) (BigCellRing t R) :=
  inferInstanceAs
    (Algebra (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R)
      (Localization.Away (bigCellTorusProd t R)))

instance instIsLocalizationAwayBigCellRing (R : Type*) [CommRing R] :
    IsLocalization.Away (bigCellTorusProd t R) (BigCellRing t R) :=
  inferInstanceAs
    (IsLocalization.Away (bigCellTorusProd t R) (Localization.Away (bigCellTorusProd t R)))

instance instIsScalarTowerIntBigCellRing (R : Type*) [CommRing R] :
    IsScalarTower ℤ (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R) (BigCellRing t R) :=
  IsScalarTower.of_algebraMap_eq fun n => by simp

theorem bigCellTorusProd_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    bigCellTorusProd t R ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin t.numRoots ⊕ Fin t.rank => (1 : R))) h
  simp [bigCellTorusProd] at h1

theorem powers_bigCellTorusProd_le_nonZeroDivisors (R : Type*) [CommRing R] [IsDomain R] :
    Submonoid.powers (bigCellTorusProd t R) ≤ nonZeroDivisors _ :=
  Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (bigCellTorusProd_ne_zero t R))

theorem isDomain_bigCellRing (R : Type*) [CommRing R] [IsDomain R] :
    IsDomain (BigCellRing t R) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_bigCellTorusProd_le_nonZeroDivisors t R)

theorem charZero_bigCellRing (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    CharZero (BigCellRing t R) := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R) (BigCellRing t R)) :=
    IsLocalization.injective (BigCellRing t R) (powers_bigCellTorusProd_le_nonZeroDivisors t R)
  refine ⟨fun m n h => ?_⟩
  have h' : (m : MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R) = n :=
    hinj (by simpa only [map_natCast] using h)
  have h'' : (m : R) = n := MvPolynomial.C_injective _ _ (by simpa only [map_natCast] using h')
  exact Nat.cast_injective h''

/-- The `k`-th torus coordinate unit `T_k ∈ (BigCellRing t R)ˣ`. -/
noncomputable def bigCellTorusUnit (R : Type*) [CommRing R] (k : Fin t.rank) :
    (BigCellRing t R)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := BigCellRing t R) (bigCellTorusProd t R)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))).unit

@[simp]
theorem coe_bigCellTorusUnit (R : Type*) [CommRing R] (k : Fin t.rank) :
    (bigCellTorusUnit t R k : BigCellRing t R) =
      algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R) (BigCellRing t R)
        (MvPolynomial.X (.inr k)) :=
  IsUnit.unit_spec _

/-- The `γ`-th root coordinate `X_γ ∈ BigCellRing t R`. -/
noncomputable def bigCellRootVar (R : Type*) [CommRing R] (γ : Fin t.numRoots) :
    BigCellRing t R :=
  algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) R) (BigCellRing t R)
    (MvPolynomial.X (.inl γ))

/-- Evaluation of `BigCellRing t ℤ` at root parameters `u` and torus parameters `s`. -/
noncomputable def evalBigCell {A : Type v} [CommRing A] [Algebra ℤ A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    BigCellRing t ℤ →ₐ[ℤ] A :=
  IsLocalization.Away.liftAlgHom (bigCellTorusProd t ℤ)
    (f := MvPolynomial.aeval (Sum.elim u fun k => (s k : A)))
    (by
      simp only [bigCellTorusProd, map_prod, MvPolynomial.aeval_X, Sum.elim_inr]
      exact IsUnit.prod_univ_iff.mpr fun k => (s k).isUnit)

@[simp]
theorem evalBigCell_bigCellRootVar {A : Type v} [CommRing A] [Algebra ℤ A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) (γ : Fin t.numRoots) :
    evalBigCell t u s (bigCellRootVar t ℤ γ) = u γ := by
  simp [evalBigCell, bigCellRootVar]

theorem evalBigCell_bigCellTorusUnit {A : Type v} [CommRing A] [Algebra ℤ A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) (k : Fin t.rank) :
    Units.map (evalBigCell t u s).toRingHom.toMonoidHom (bigCellTorusUnit t ℤ k) = s k := by
  apply Units.ext
  simp [evalBigCell]

/-- Base change equivalence `BigCellRing t ℤ ⊗[ℤ] A ≃ₐ[ℤ] BigCellRing t A`. -/
noncomputable def bigCellTensorEquiv (A : Type v) [CommRing A] :
    BigCellRing t ℤ ⊗[ℤ] A ≃ₐ[ℤ] BigCellRing t A := by
  let fL : BigCellRing t ℤ →ₐ[ℤ] BigCellRing t A :=
    evalBigCell t (bigCellRootVar t A) (bigCellTorusUnit t A)
  let fR : A →ₐ[ℤ] BigCellRing t A :=
    (IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) A)
      (BigCellRing t A)).comp (MvPolynomial.C.toIntAlgHom)
  let toFun : BigCellRing t ℤ ⊗[ℤ] A →ₐ[ℤ] BigCellRing t A :=
    Algebra.TensorProduct.lift fL fR fun _ _ => mul_comm _ _
  let incL : BigCellRing t ℤ →ₐ[ℤ] BigCellRing t ℤ ⊗[ℤ] A :=
    Algebra.TensorProduct.includeLeft
  let incR : A →ₐ[ℤ] BigCellRing t ℤ ⊗[ℤ] A :=
    Algebra.TensorProduct.includeRight
  let gPoly :
      MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) A →ₐ[ℤ] BigCellRing t ℤ ⊗[ℤ] A :=
    (MvPolynomial.eval₂Hom incR.toRingHom
      (fun v => incL
        (algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ) (BigCellRing t ℤ)
          (MvPolynomial.X v)))).toIntAlgHom
  have hgUnit : IsUnit (gPoly (bigCellTorusProd t A)) := by
    have hprod : gPoly (bigCellTorusProd t A) =
        incL (algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ) (BigCellRing t ℤ)
          (bigCellTorusProd t ℤ)) := by
      change MvPolynomial.eval₂Hom incR.toRingHom
        (fun v => incL
          (algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ) (BigCellRing t ℤ)
            (MvPolynomial.X v))) (bigCellTorusProd t A) = _
      simp [bigCellTorusProd, map_prod]
    rw [hprod]
    exact (IsLocalization.Away.algebraMap_isUnit (bigCellTorusProd t ℤ)).map _
  let invFun : BigCellRing t A →ₐ[ℤ] BigCellRing t ℤ ⊗[ℤ] A :=
    IsLocalization.Away.liftAlgHom (bigCellTorusProd t A) (f := gPoly) hgUnit
  have hinv_eq (p : MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) A) :
      invFun (algebraMap _ (BigCellRing t A) p) = gPoly p :=
    IsLocalization.Away.lift_eq (bigCellTorusProd t A) hgUnit p
  have hgC (a : A) : gPoly (MvPolynomial.C a) = (1 : BigCellRing t ℤ) ⊗ₜ[ℤ] a := by
    change MvPolynomial.eval₂Hom incR.toRingHom _ (MvPolynomial.C a) = _
    simp [incR]
  have hgX (v : Fin t.numRoots ⊕ Fin t.rank) :
      gPoly (MvPolynomial.X v) =
        algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ) (BigCellRing t ℤ)
          (MvPolynomial.X v) ⊗ₜ[ℤ] (1 : A) := by
    change MvPolynomial.eval₂Hom incR.toRingHom _ (MvPolynomial.X v) = _
    simp [incL]
  have hto_tmul (b : BigCellRing t ℤ) (a : A) : toFun (b ⊗ₜ[ℤ] a) = fL b * fR a := rfl
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (bigCellTorusProd t A))
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply,
        hinv_eq, hgC, hto_tmul, map_one, one_mul, fR]
      rfl
    · rintro (γ | k)
      · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply,
          hinv_eq, hgX, hto_tmul, map_one, mul_one, fL]
        exact evalBigCell_bigCellRootVar t (bigCellRootVar t A) (bigCellTorusUnit t A) γ
      · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply,
          hinv_eq, hgX, hto_tmul, map_one, mul_one, fL]
        rw [← coe_bigCellTorusUnit t ℤ k, ← coe_bigCellTorusUnit t A k]
        exact congrArg Units.val
          (evalBigCell_bigCellTorusUnit t (bigCellRootVar t A) (bigCellTorusUnit t A) k)
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (bigCellTorusProd t ℤ))
      apply MvPolynomial.ringHom_ext
      · intro n; simp
      · rintro (γ | k)
        · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply,
            Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply, hto_tmul, map_one, mul_one]
          change invFun (fL (bigCellRootVar t ℤ γ)) = _
          rw [evalBigCell_bigCellRootVar, bigCellRootVar, hinv_eq, hgX]
        · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply,
            Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply, hto_tmul, map_one, mul_one]
          have hf : fL (bigCellTorusUnit t ℤ k) = bigCellTorusUnit t A k :=
            congrArg Units.val (evalBigCell_bigCellTorusUnit t (bigCellRootVar t A)
              (bigCellTorusUnit t A) k)
          rw [← coe_bigCellTorusUnit t ℤ k, hf, coe_bigCellTorusUnit, hinv_eq, hgX,
            coe_bigCellTorusUnit]
    · ext a
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply, hto_tmul, map_one, one_mul, fR]
      exact (hinv_eq (MvPolynomial.C a)).trans (hgC a)

@[simp]
theorem bigCellTensorEquiv_tmul_one {A : Type v} [CommRing A] (b : BigCellRing t ℤ) :
    bigCellTensorEquiv t A (b ⊗ₜ[ℤ] 1) =
      evalBigCell t (bigCellRootVar t A) (bigCellTorusUnit t A) b := by
  change evalBigCell t (bigCellRootVar t A) (bigCellTorusUnit t A) b *
    ((IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) A)
      (BigCellRing t A)).comp MvPolynomial.C.toIntAlgHom) 1 = _
  rw [map_one, mul_one]

@[simp]
theorem bigCellTensorEquiv_one_tmul {A : Type v} [CommRing A] (a : A) :
    bigCellTensorEquiv t A (1 ⊗ₜ[ℤ] a) =
      algebraMap (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) A) (BigCellRing t A)
        (MvPolynomial.C a) := by
  change evalBigCell t (bigCellRootVar t A) (bigCellTorusUnit t A) 1 *
    ((IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) A)
      (BigCellRing t A)).comp MvPolynomial.C.toIntAlgHom) a = _
  rw [map_one, one_mul]
  rfl

variable {t} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The universal negative unipotent big-cell factor in `D.points (BigCellRing t R)`. -/
noncomputable def uNegBig (R : Type*) [CommRing R] : D.points (BigCellRing t R) :=
  (D.sortedNegRoots.map fun γ =>
    D.rootSubgroupPoints γ (BigCellRing t R) (ofAdd (bigCellRootVar t R γ))).prod

/-- The universal torus big-cell factor in `D.points (BigCellRing t R)`. -/
noncomputable def tBig (R : Type*) [CommRing R] : D.points (BigCellRing t R) :=
  D.torusPoints (BigCellRing t R) (bigCellTorusUnit t R)

/-- The universal positive unipotent big-cell factor in `D.points (BigCellRing t R)`. -/
noncomputable def uPosBig (R : Type*) [CommRing R] : D.points (BigCellRing t R) :=
  (D.sortedPosRoots.map fun γ =>
    D.rootSubgroupPoints γ (BigCellRing t R) (ofAdd (bigCellRootVar t R γ))).prod

/-- The universal big-cell point `uNegBig * tBig * uPosBig ∈ D.points (BigCellRing t R)`. -/
noncomputable def gBig (R : Type*) [CommRing R] : D.points (BigCellRing t R) :=
  D.uNegBig R * D.tBig R * D.uPosBig R

theorem uNegBig_mem_negativePoints (R : Type*) [CommRing R] :
    D.uNegBig R ∈ D.negativePoints (BigCellRing t R) :=
  Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    exact D.rootSubgroupPoints_mem_negativePoints _ ((D.mem_sortedNegRoots_iff γ).mp hγ) _

theorem uPosBig_mem_positivePoints (R : Type*) [CommRing R] :
    D.uPosBig R ∈ D.positivePoints (BigCellRing t R) :=
  Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    exact D.positivePoints_le_iff.mp le_rfl γ ((D.mem_sortedPosRoots_iff γ).mp hγ) _

theorem gBig_mem_generatedSubgroup (R : Type*) [CommRing R] :
    D.gBig R ∈ D.generatedSubgroup (BigCellRing t R) :=
  mul_mem (mul_mem (D.negativePoints_le_generatedSubgroup _ (D.uNegBig_mem_negativePoints R))
    (D.torusPoints_mem_generatedSubgroup _ _))
    (D.positivePoints_le_generatedSubgroup _ (D.uPosBig_mem_positivePoints R))

theorem map_gBig_evalBigCell {A : Type v} [CommRing A] [Algebra ℤ A]
    (u : Fin t.numRoots → A) (s : Fin t.rank → Aˣ) :
    (D.pointsPresentation (BigCellRing t ℤ)).map (D.pointsPresentation A)
        (evalBigCell t u s).toRingHom (D.gBig ℤ) =
      (D.sortedNegRoots.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod *
        D.torusPoints A s *
        (D.sortedPosRoots.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod := by
  have hlist (l : List (Fin t.numRoots)) :
      (D.pointsPresentation (BigCellRing t ℤ)).map (D.pointsPresentation A)
          (evalBigCell t u s).toRingHom
          (l.map fun γ => D.rootSubgroupPoints γ (BigCellRing t ℤ)
            (ofAdd (bigCellRootVar t ℤ γ))).prod =
        (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod := by
    induction l with
    | nil => simp
    | cons γ l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]
      congr 1
      rw [D.map_rootSubgroupPoints]
      simp [toAdd_ofAdd]
  simp only [gBig, uNegBig, tBig, uPosBig, map_mul, hlist, D.map_torusPoints]
  congr 2
  apply congrArg (D.torusPoints A)
  funext k
  exact evalBigCell_bigCellTorusUnit t u s k

end BigCellRing

/-! ### Part 4: Hopf-ideal identification and universal big-cell isomorphism -/

section BigCellIso

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Ambient evaluation `α₀ : 𝒪(GL_n) →ₐ[ℤ] BigCellRing t ℤ` at `D.gBig ℤ`. -/
noncomputable def bigCellAmbientHom :
    GeneralLinear.coordinateHopfAlgebra ℤ D.dim →ₐ[ℤ] BigCellRing t ℤ :=
  ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
    (D.gBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ))).ofConv

theorem comp_bigCellAmbientHom_eq_symm_map {A : Type v} [CommRing A] [Algebra ℤ A]
    (φ : BigCellRing t ℤ →ₐ[ℤ] A) :
    φ.comp D.bigCellAmbientHom =
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
        (((D.pointsPresentation (BigCellRing t ℤ)).map (D.pointsPresentation A)
          φ.toRingHom (D.gBig ℤ) : D.points A) :
          Matrix.GeneralLinearGroup (Fin D.dim) A)).ofConv := by
  have h := GeneralLinear.mapValue_pointsMulEquiv_symm_apply D.dim φ
    (D.gBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ))
  ext x
  have hx := congrArg (fun q : WithConv (_ →ₐ[ℤ] A) => q.ofConv x) h
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hx
  rw [GeneralLinear.IntegralPointsPresentation.coe_map]
  exact hx

private theorem algTensorMap_injective_of_isDedekindDomain {R A B : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (hB : Module.IsTorsionFree R B) (f : A →ₐ[R] B) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f f) := by
  have hA : Module.IsTorsionFree R A := Module.IsTorsionFree.of_smul_eq_zero fun r a hra =>
    (smul_eq_zero.mp (by simpa [map_smul, map_zero] using congrArg f hra)).imp_right
      fun h0 => hf (h0.trans (map_zero f).symm)
  let _ := hB; let _ := hA
  have h1 : Function.Injective (f.toLinearMap.rTensor A) :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  have h2 : Function.Injective (f.toLinearMap.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  have hcomp : (Algebra.TensorProduct.map f f : A ⊗[R] A → B ⊗[R] B) =
      (f.toLinearMap.lTensor B) ∘ (f.toLinearMap.rTensor A) := by
    funext z; induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp [hx, hy]
  rw [hcomp]; exact h2.comp h1

/-- **Step A**: The defining Hopf ideal of `D` equals `ker D.bigCellAmbientHom`. -/
theorem definingIdeal_toIdeal_eq_ker_bigCellAmbientHom :
    D.definingIdeal.toIdeal = RingHom.ker D.bigCellAmbientHom.toRingHom := by
  let H := GeneralLinear.coordinateHopfAlgebra ℤ D.dim
  let B := BigCellRing t ℤ
  let K : Ideal H := RingHom.ker D.bigCellAmbientHom.toRingHom
  have hle : D.definingIdeal.toIdeal ≤ K := by
    intro x hx; rw [RingHom.mem_ker]
    exact (D.mem_points_iff B _).mp (D.gBig ℤ).2 x hx
  have hBdom : IsDomain B := isDomain_bigCellRing t ℤ
  have hBcz : CharZero B := charZero_bigCellRing t ℤ
  let Q := H ⧸ K
  let q : H →ₐ[ℤ] Q := Ideal.Quotient.mkₐ ℤ K
  let ιQ : Q →ₐ[ℤ] B := Ideal.Quotient.liftₐ K D.bigCellAmbientHom (fun _ hx => hx)
  have hιQ_inj : Function.Injective ιQ := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]; change x - y ∈ K
    rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr hab
  -- Helper: any point `g ∈ D.points L` in `U⁻(L) * T(L) * U⁺(L)` kills `K`.
  have hkill_bigCell {L : Type} [CommRing L] [Algebra ℤ L] (g : D.points L)
      (hg : ∃ uNeg ∈ D.negativePoints L, ∃ s : Fin t.rank → Lˣ,
        ∃ uPos ∈ D.positivePoints L, g = uNeg * D.torusPoints L s * uPos) :
      ∀ x ∈ K, ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
        (g : Matrix.GeneralLinearGroup (Fin D.dim) L)).ofConv x = 0 := by
    obtain ⟨uNeg, huNeg, s, uPos, huPos, rfl⟩ := hg
    obtain ⟨fNeg, rfl⟩ := (D.mem_negativePoints_iff_exists_prod L D.sortedNegRoots
      D.sortedNegRoots_nodup D.mem_sortedNegRoots_iff uNeg).mp huNeg
    obtain ⟨fPos, rfl⟩ := (D.mem_positivePoints_iff_exists_prod L D.sortedPosRoots
      D.sortedPosRoots_nodup D.mem_sortedPosRoots_iff uPos).mp huPos
    let u : Fin t.numRoots → L := fun γ =>
      if γ ∈ D.sortedPosRoots then fPos γ else fNeg γ
    have hmap : (D.pointsPresentation B).map (D.pointsPresentation L)
        (evalBigCell t u s).toRingHom (D.gBig ℤ) =
        (D.sortedNegRoots.map fun γ => D.rootSubgroupPoints γ L (ofAdd (fNeg γ))).prod *
          D.torusPoints L s *
          (D.sortedPosRoots.map fun γ => D.rootSubgroupPoints γ L (ofAdd (fPos γ))).prod := by
      rw [D.map_gBig_evalBigCell]
      congr 2
      · congr 1
        refine List.map_congr_left fun γ hγ => ?_
        have hneg := (D.mem_sortedNegRoots_iff γ).mp hγ
        have hnotpos : γ ∉ D.sortedPosRoots := fun hp =>
          (disjoint_posRoots_negRoots (t.rationalRootSystem ht) (t.rationalBase ht)).le_bot
            ⟨(D.mem_sortedPosRoots_iff γ).mp hp, hneg⟩
        simp [u, hnotpos]
      · refine List.map_congr_left fun γ hγ => ?_
        simp [u, hγ]
    intro x hx
    have hcomp := D.comp_bigCellAmbientHom_eq_symm_map (evalBigCell t u s)
    rw [hmap] at hcomp
    have hx0 : D.bigCellAmbientHom x = 0 := RingHom.mem_ker.mp hx
    simpa [hx0] using (congrArg (fun f : H →ₐ[ℤ] L => f x) hcomp).symm
  have hgen_map {L : Type} [CommRing L] [Algebra ℤ L] (φ : B →ₐ[ℤ] L) :
      (D.pointsPresentation B).map (D.pointsPresentation L) φ.toRingHom (D.gBig ℤ) ∈
        D.generatedSubgroup L := by
    have hle' : D.generatedSubgroup B ≤
        Subgroup.comap ((D.pointsPresentation B).map (D.pointsPresentation L) φ.toRingHom)
          (D.generatedSubgroup L) := by
      rw [D.generatedSubgroup_def, Subgroup.closure_le]
      rintro _ (hx | ⟨s, rfl⟩)
      · rw [Set.mem_iUnion] at hx
        obtain ⟨γ, u, rfl⟩ := hx
        change (D.pointsPresentation B).map (D.pointsPresentation L) φ.toRingHom
          (D.rootSubgroupPoints γ B u) ∈ D.generatedSubgroup L
        rw [D.map_rootSubgroupPoints]
        exact D.rootSubgroupPoints_mem_generatedSubgroup L γ _
      · change (D.pointsPresentation B).map (D.pointsPresentation L) φ.toRingHom
          (D.torusPoints B s) ∈ D.generatedSubgroup L
        rw [D.map_torusPoints]
        exact D.torusPoints_mem_generatedSubgroup L _
    exact hle' (D.gBig_mem_generatedSubgroup ℤ)
  have hmap_ev0 : (D.pointsPresentation B).map (D.pointsPresentation ℤ)
      (evalBigCell t (0 : Fin t.numRoots → ℤ) 1).toRingHom (D.gBig ℤ) = 1 := by
    rw [D.map_gBig_evalBigCell]
    have hpos1 : (D.sortedPosRoots.map fun γ =>
        D.rootSubgroupPoints γ ℤ (ofAdd (0 : ℤ))).prod = 1 :=
      List.prod_eq_one fun y hy => by
        obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy; simp [ofAdd_zero]
    have hneg1 : (D.sortedNegRoots.map fun γ =>
        D.rootSubgroupPoints γ ℤ (ofAdd (0 : ℤ))).prod = 1 :=
      List.prod_eq_one fun y hy => by
        obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy; simp [ofAdd_zero]
    simp only [Pi.zero_apply]
    rw [hpos1, hneg1]; simp
  -- Assemble the Hopf ideal `J` with underlying ideal `K`.
  let J : HopfIdeal ℤ H := by
    refine HopfIdeal.ofIdeal K ?_ ?_ ?_
    · -- Comultiplication maps `K` into `K ⊗ H + H ⊗ K`.
      let _ := hBdom
      let B₂ := BigCellRing t B
      have hB₂dom : IsDomain B₂ := isDomain_bigCellRing t B
      let _ := hB₂dom
      let eBB : B ⊗[ℤ] B ≃ₐ[ℤ] B₂ := bigCellTensorEquiv t B
      let L := FractionRing B₂
      let ιL : B₂ →ₐ[ℤ] L := IsScalarTower.toAlgHom ℤ B₂ L
      have hιL_inj : Function.Injective ιL := IsFractionRing.injective B₂ L
      let emb : B ⊗[ℤ] B →ₐ[ℤ] L := ιL.comp eBB.toAlgHom
      have hemb_inj : Function.Injective emb := hιL_inj.comp eBB.injective
      let i₁ : B →ₐ[ℤ] L := emb.comp Algebra.TensorProduct.includeLeft
      let i₂ : B →ₐ[ℤ] L := emb.comp Algebra.TensorProduct.includeRight
      let g₁ : D.points L := (D.pointsPresentation B).map (D.pointsPresentation L) i₁.toRingHom
        (D.gBig ℤ)
      let g₂ : D.points L := (D.pointsPresentation B).map (D.pointsPresentation L) i₂.toRingHom
        (D.gBig ℤ)
      have hmul_gen : g₁ * g₂ ∈ D.generatedSubgroup L :=
        mul_mem (hgen_map i₁) (hgen_map i₂)
      let incL : B →ₐ[ℤ] B ⊗[ℤ] B := Algebra.TensorProduct.includeLeft
      let incR : B →ₐ[ℤ] B ⊗[ℤ] B := Algebra.TensorProduct.includeRight
      let g₁BB : D.points (B ⊗[ℤ] B) := (D.pointsPresentation B).map
        (D.pointsPresentation (B ⊗[ℤ] B)) incL.toRingHom (D.gBig ℤ)
      let g₂BB : D.points (B ⊗[ℤ] B) := (D.pointsPresentation B).map
        (D.pointsPresentation (B ⊗[ℤ] B)) incR.toRingHom (D.gBig ℤ)
      have hg12_eq : (D.pointsPresentation (B ⊗[ℤ] B)).map (D.pointsPresentation L)
          emb.toRingHom (g₁BB * g₂BB) = g₁ * g₂ := by
        rw [map_mul]; congr 1
        · exact (congrArg (fun f : D.points B →* D.points L => f (D.gBig ℤ))
            (GeneralLinear.IntegralPointsPresentation.map_comp (D.pointsPresentation B)
              (D.pointsPresentation (B ⊗[ℤ] B)) (D.pointsPresentation L)
              incL.toRingHom emb.toRingHom)).symm
        · exact (congrArg (fun f : D.points B →* D.points L => f (D.gBig ℤ))
            (GeneralLinear.IntegralPointsPresentation.map_comp (D.pointsPresentation B)
              (D.pointsPresentation (B ⊗[ℤ] B)) (D.pointsPresentation L)
              incR.toRingHom emb.toRingHom)).symm
      have hmin_mul (i : Fin D.dim) :
          IsUnit (((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin D.dim) L) :
            Matrix (Fin D.dim) (Fin D.dim) L).toSquareBlockProp
              fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
        have hdet_ne :
            ((((g₁BB * g₂BB : D.points (B ⊗[ℤ] B)) :
              Matrix.GeneralLinearGroup (Fin D.dim) (B ⊗[ℤ] B)) :
              Matrix (Fin D.dim) (Fin D.dim) (B ⊗[ℤ] B)).toSquareBlockProp
                fun j => D.weightRankFun j ≤ D.weightRankFun i).det ≠ 0 := by
          intro h0
          let ev0 : B →ₐ[ℤ] ℤ := evalBigCell t (0 : Fin t.numRoots → ℤ) 1
          let ev00 : B ⊗[ℤ] B →ₐ[ℤ] ℤ :=
            Algebra.TensorProduct.lift ev0 ev0 fun _ _ => mul_comm _ _
          have hev := congrArg ev00.toRingHom h0; rw [map_zero] at hev
          have hmap1 : (D.pointsPresentation (B ⊗[ℤ] B)).map (D.pointsPresentation ℤ)
              ev00.toRingHom (g₁BB * g₂BB) = 1 := by
            rw [map_mul]
            have h1 : (D.pointsPresentation (B ⊗[ℤ] B)).map (D.pointsPresentation ℤ)
                ev00.toRingHom g₁BB = 1 := by
              have hc := GeneralLinear.IntegralPointsPresentation.map_comp (D.pointsPresentation B)
                (D.pointsPresentation (B ⊗[ℤ] B)) (D.pointsPresentation ℤ)
                incL.toRingHom ev00.toRingHom
              have hcomp_eq : ev00.toRingHom.comp incL.toRingHom = ev0.toRingHom :=
                congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft ev0 ev0 _)
              rw [hcomp_eq] at hc; rw [← hmap_ev0]
              exact (congrArg (fun f : D.points B →* D.points ℤ => f (D.gBig ℤ)) hc).symm
            have h2 : (D.pointsPresentation (B ⊗[ℤ] B)).map (D.pointsPresentation ℤ)
                ev00.toRingHom g₂BB = 1 := by
              have hc := GeneralLinear.IntegralPointsPresentation.map_comp (D.pointsPresentation B)
                (D.pointsPresentation (B ⊗[ℤ] B)) (D.pointsPresentation ℤ)
                incR.toRingHom ev00.toRingHom
              have hcomp_eq : ev00.toRingHom.comp incR.toRingHom = ev0.toRingHom :=
                congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight' ev0 ev0 _)
              rw [hcomp_eq] at hc; rw [← hmap_ev0]
              exact (congrArg (fun f : D.points B →* D.points ℤ => f (D.gBig ℤ)) hc).symm
            rw [h1, h2, mul_one]
          have hmat1 : ((((g₁BB * g₂BB : D.points (B ⊗[ℤ] B)) :
                Matrix.GeneralLinearGroup (Fin D.dim) (B ⊗[ℤ] B)) :
                Matrix (Fin D.dim) (Fin D.dim) (B ⊗[ℤ] B)).map ev00.toRingHom) = 1 := by
            ext r c
            have hrc := congrArg (fun g : D.points ℤ =>
              ((g : Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
                Matrix (Fin D.dim) (Fin D.dim) ℤ) r c) hmap1
            rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply,
              OneMemClass.coe_one, Units.val_one] at hrc; exact hrc
          rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.map_toSquareBlockProp,
            hmat1] at hev
          have hsub1 : ((1 : Matrix (Fin D.dim) (Fin D.dim) ℤ).toSquareBlockProp
              fun j => D.weightRankFun j ≤ D.weightRankFun i) = 1 := by
            ext a b; simp [Matrix.toSquareBlockProp, Matrix.one_apply, Subtype.ext_iff]
          rw [hsub1, Matrix.det_one] at hev; exact one_ne_zero hev
        have hmatL : ((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin D.dim) L) :
              Matrix (Fin D.dim) (Fin D.dim) L) =
              ((((g₁BB * g₂BB : D.points (B ⊗[ℤ] B)) :
                Matrix.GeneralLinearGroup (Fin D.dim) (B ⊗[ℤ] B)) :
                Matrix (Fin D.dim) (Fin D.dim) (B ⊗[ℤ] B))).map emb.toRingHom := by
          ext r c
          have hrc := congrArg (fun g : D.points L =>
            ((g : Matrix.GeneralLinearGroup (Fin D.dim) L) :
              Matrix (Fin D.dim) (Fin D.dim) L) r c) hg12_eq
          rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply] at hrc; exact hrc.symm
        rw [hmatL, Matrix.map_toSquareBlockProp, ← RingHom.mapMatrix_apply,
          ← RingHom.map_det emb.toRingHom]
        exact isUnit_iff_ne_zero.mpr (fun h0 => hdet_ne (hemb_inj (by simpa using h0)))
      have hbig_mul := D.mem_bigCell_of_isUnit_leading_minors L hmul_gen hmin_mul
      let _ : @IsScalarTower ℤ ℤ Q Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
        IsScalarTower.of_algebraMap_eq fun n => by simp [eq_intCast]
      let _ : @IsScalarTower ℤ ℤ H Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
        IsScalarTower.of_algebraMap_eq fun n => by simp [eq_intCast]
      have hBtf : @Module.IsTorsionFree ℤ B _ _ Algebra.toModule :=
        Module.IsTorsionFree.of_smul_eq_zero fun n b hnb => by
          let _ := hBdom; let _ := hBcz
          rw [Algebra.smul_def, eq_intCast, mul_eq_zero] at hnb
          exact hnb.imp_left fun h => Int.cast_eq_zero.mp h
      have hιQ_tensor_inj : Function.Injective (Algebra.TensorProduct.map ιQ ιQ) :=
        algTensorMap_injective_of_isDedekindDomain hBtf ιQ hιQ_inj
      intro x hx
      have hzero_L : (emb.comp (Algebra.TensorProduct.map D.bigCellAmbientHom D.bigCellAmbientHom))
          (Coalgebra.comul (R := ℤ) x) = 0 := by
        have hz := hkill_bigCell (g₁ * g₂) hbig_mul x hx
        have hlift : Algebra.TensorProduct.lift (i₁.comp D.bigCellAmbientHom)
            (i₂.comp D.bigCellAmbientHom) (fun _ _ => mul_comm _ _) =
            emb.comp (Algebra.TensorProduct.map D.bigCellAmbientHom D.bigCellAmbientHom) := by
          apply Algebra.TensorProduct.ext <;> ext y
          · change i₁ (D.bigCellAmbientHom y) * i₂ (D.bigCellAmbientHom 1) = _
            simp [i₁, i₂, ← Algebra.TensorProduct.one_def]
          · change i₁ (D.bigCellAmbientHom 1) * i₂ (D.bigCellAmbientHom y) = _
            simp [i₁, i₂, ← Algebra.TensorProduct.one_def]
        rw [Subgroup.coe_mul, map_mul, AlgHom.convMul_apply,
          ← D.comp_bigCellAmbientHom_eq_symm_map i₁,
          ← D.comp_bigCellAmbientHom_eq_symm_map i₂, hlift] at hz
        exact hz
      have hzero_BB : (Algebra.TensorProduct.map D.bigCellAmbientHom D.bigCellAmbientHom)
          (Coalgebra.comul (R := ℤ) x) = 0 :=
        hemb_inj (by simpa [AlgHom.comp_apply] using hzero_L)
      have hfac : Algebra.TensorProduct.map D.bigCellAmbientHom D.bigCellAmbientHom =
          (Algebra.TensorProduct.map ιQ ιQ).comp (Algebra.TensorProduct.map q q) := by
        apply Algebra.TensorProduct.ext <;> ext y <;> (simp [ιQ, q]; rfl)
      have hzero_QQ : (Algebra.TensorProduct.map q q) (Coalgebra.comul (R := ℤ) x) = 0 :=
        hιQ_tensor_inj (by simpa [hfac] using hzero_BB)
      have hker_qq := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
        (Ideal.Quotient.mkₐ_surjective ℤ K) (Ideal.Quotient.mkₐ_surjective ℤ K)
      have hqker : RingHom.ker q = K := by
        rw [← RingHom.ker_coe_toRingHom]; exact Ideal.Quotient.mkₐ_ker ℤ K
      rw [hqker] at hker_qq
      exact hker_qq ▸ RingHom.mem_ker.mpr hzero_QQ
    · -- Counit vanishes on `K`.
      intro x hx
      have h1 : (1 : D.points ℤ) = 1 * D.torusPoints ℤ 1 * 1 := by simp
      have hz := hkill_bigCell (L := ℤ) 1
        ⟨1, Subgroup.one_mem _, 1, 1, Subgroup.one_mem _, h1⟩ x hx
      rw [OneMemClass.coe_one, map_one, AlgHom.convOne_apply] at hz; simpa using hz
    · -- Antipode preserves `K`.
      let _ := hBdom
      let L := FractionRing B
      let ιL : B →ₐ[ℤ] L := IsScalarTower.toAlgHom ℤ B L
      have hιL_inj : Function.Injective ιL := IsFractionRing.injective B L
      let gL : D.points L := (D.pointsPresentation B).map (D.pointsPresentation L) ιL.toRingHom
        (D.gBig ℤ)
      have hginv_gen : gL⁻¹ ∈ D.generatedSubgroup L := inv_mem (hgen_map ιL)
      have hmin_inv (i : Fin D.dim) :
          IsUnit ((((gL⁻¹ : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
            Matrix (Fin D.dim) (Fin D.dim) L).toSquareBlockProp
              fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
        have hdet_ne :
            (((((D.gBig ℤ)⁻¹ : D.points B) : Matrix.GeneralLinearGroup (Fin D.dim) B) :
              Matrix (Fin D.dim) (Fin D.dim) B).toSquareBlockProp
                fun j => D.weightRankFun j ≤ D.weightRankFun i).det ≠ 0 := by
          intro h0
          have hev := congrArg (evalBigCell t (0 : Fin t.numRoots → ℤ) 1).toRingHom h0
          rw [map_zero] at hev
          have hmap1 : (D.pointsPresentation B).map (D.pointsPresentation ℤ)
              (evalBigCell t (0 : Fin t.numRoots → ℤ) 1).toRingHom (D.gBig ℤ)⁻¹ = 1 := by
            rw [map_inv, hmap_ev0, inv_one]
          have hmat1 :
              (((((D.gBig ℤ)⁻¹ : D.points B) : Matrix.GeneralLinearGroup (Fin D.dim) B) :
                Matrix (Fin D.dim) (Fin D.dim) B).map
                  (evalBigCell t (0 : Fin t.numRoots → ℤ) 1).toRingHom) = 1 := by
            ext r c
            have hrc := congrArg (fun g : D.points ℤ =>
              ((g : Matrix.GeneralLinearGroup (Fin D.dim) ℤ) :
                Matrix (Fin D.dim) (Fin D.dim) ℤ) r c) hmap1
            rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply,
              OneMemClass.coe_one, Units.val_one] at hrc; exact hrc
          rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.map_toSquareBlockProp,
            hmat1] at hev
          have hsub1 : ((1 : Matrix (Fin D.dim) (Fin D.dim) ℤ).toSquareBlockProp
              fun j => D.weightRankFun j ≤ D.weightRankFun i) = 1 := by
            ext a b; simp [Matrix.toSquareBlockProp, Matrix.one_apply, Subtype.ext_iff]
          rw [hsub1, Matrix.det_one] at hev; exact one_ne_zero hev
        have hmatL :
            (((gL⁻¹ : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L) :
              Matrix (Fin D.dim) (Fin D.dim) L) =
              (((((D.gBig ℤ)⁻¹ : D.points B) : Matrix.GeneralLinearGroup (Fin D.dim) B) :
                Matrix (Fin D.dim) (Fin D.dim) B)).map ιL.toRingHom := by
          ext r c
          have hinv := map_inv
            ((D.pointsPresentation B).map (D.pointsPresentation L) ιL.toRingHom) (D.gBig ℤ)
          have hrc := congrArg (fun g : D.points L =>
            ((g : Matrix.GeneralLinearGroup (Fin D.dim) L) :
              Matrix (Fin D.dim) (Fin D.dim) L) r c) hinv
          rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply] at hrc; exact hrc.symm
        rw [hmatL, Matrix.map_toSquareBlockProp, ← RingHom.mapMatrix_apply,
          ← RingHom.map_det ιL.toRingHom]
        exact isUnit_iff_ne_zero.mpr (fun h0 => hdet_ne (hιL_inj (by simpa using h0)))
      have hbig_inv := D.mem_bigCell_of_isUnit_leading_minors L hginv_gen hmin_inv
      intro x hx
      rw [RingHom.mem_ker]; apply hιL_inj; rw [map_zero]
      have hcomp := D.comp_bigCellAmbientHom_eq_symm_map ιL
      have hz := hkill_bigCell gL⁻¹ hbig_inv x hx
      have hinv_pt : ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
          ((gL⁻¹ : D.points L) : Matrix.GeneralLinearGroup (Fin D.dim) L)).ofConv x =
          ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
            (gL : Matrix.GeneralLinearGroup (Fin D.dim) L)).ofConv
              (HopfAlgebra.antipode ℤ x) := by
        rw [Subgroup.coe_inv, map_inv, WithConv.algHom_inv_apply]
      rw [hinv_pt, ← hcomp] at hz; simpa [AlgHom.comp_apply] using hz
  -- Show `J ≤ D.definingIdeal` via `le_kostantToralDefiningIdeal_iff`.
  have hge : J ≤ D.definingIdeal := by
    rw [UniversalEnvelopingAlgebra.le_kostantToralDefiningIdeal_iff]
    constructor
    · intro i x hx
      rw [RingHom.mem_ker]
      let Hga := AdditiveGroup.coordinateHopfAlgebra ℤ
      let _ : Algebra ℤ Hga := Ring.toIntAlgebra Hga
      let z : Hga := SymmetricAlgebra.ι ℤ ℤ 1
      let qga := (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := Hga)).symm (ofAdd z)
      have hroot_mem :
          ∃ γ : Fin t.numRoots,
            UniversalEnvelopingAlgebra.kostantRootSubgroupMatrix (t.lieBasis ht).rootGenerator
              (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice i
              (D.isNilpotent_representation_rootGenerator i) D.basis qga =
            (D.rootSubgroupPoints γ Hga (ofAdd z) :
              Matrix.GeneralLinearGroup (Fin D.dim) Hga) := by
        cases i with
        | inl k =>
          exact ⟨t.simpleIndex ht k,
            (D.coe_rootSubgroupPoints_simpleIndex (A := Hga) k (ofAdd z)).symm⟩
        | inr k =>
          exact ⟨(t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht k) (t.simpleIndex ht k),
            (D.coe_rootSubgroupPoints_reflectionPerm_simpleIndex (A := Hga) k (ofAdd z)).symm⟩
      obtain ⟨γ, hγ⟩ := hroot_mem
      have hbig_root : ∃ uNeg ∈ D.negativePoints Hga, ∃ s : Fin t.rank → Hgaˣ,
          ∃ uPos ∈ D.positivePoints Hga,
            D.rootSubgroupPoints γ Hga (ofAdd z) = uNeg * D.torusPoints Hga s * uPos := by
        rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ with
            hpos | hneg
        · exact ⟨1, Subgroup.one_mem _, 1, D.rootSubgroupPoints γ Hga (ofAdd z),
            D.positivePoints_le_iff.mp le_rfl γ hpos _, by simp⟩
        · exact ⟨D.rootSubgroupPoints γ Hga (ofAdd z),
            D.rootSubgroupPoints_mem_negativePoints Hga hneg _, 1, 1, Subgroup.one_mem _, by simp⟩
      have hz := hkill_bigCell (D.rootSubgroupPoints γ Hga (ofAdd z)) hbig_root x hx
      rw [← hγ] at hz
      have hcoord := UniversalEnvelopingAlgebra.pointsMulEquiv_kostantRootSubgroupCoordinateMap
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice i (D.isNilpotent_representation_rootGenerator i) D.basis
        Hga qga
      rw [← GeneralLinear.pointsMulEquiv_apply] at hcoord
      rw [← hcoord, MulEquiv.symm_apply_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hz
      have hqga_id : qga.ofConv = (RingHom.id Hga).toIntAlgHom := by
        apply SymmetricAlgebra.algHom_ext
        ext
        change qga.ofConv (SymmetricAlgebra.ι ℤ ℤ 1) = z
        exact AdditiveGroup.gaPointsMulEquiv_symm_apply_ι (R := ℤ) (A := Hga) (ofAdd z)
      rw [hqga_id] at hz
      exact hz
    · intro x hx
      rw [RingHom.mem_ker]
      let HT := MonoidAlgebra ℤ (SplitTorus.characterGroup (Fin t.rank))
      let qT : HopfAlgebra.points (R := ℤ) (H := HT) (CommAlgCat.of ℤ HT) :=
        toConv (AlgHom.id ℤ HT)
      let sT : Fin t.rank → HTˣ := SplitTorus.pointsMulEquiv qT
      have hz := hkill_bigCell (D.torusPoints HT sT)
        ⟨1, Subgroup.one_mem _, sT, 1, Subgroup.one_mem _, by simp⟩ x hx
      have hcoord := GeneralLinear.pointsMulEquiv_mapPointsFunctor_weightTorusCoordinateMap
        (R := ℤ) D.coordinateWeight (CommAlgCat.of ℤ HT) qT
      have htor : (D.torusPoints HT sT : Matrix.GeneralLinearGroup (Fin D.dim) HT) =
          diagGL fun j => torusCharacter sT (D.coordinateWeight j) := by
        rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply]
      rw [htor, ← hcoord] at hz
      have hsymm := (GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm_apply_apply
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (GeneralLinear.weightTorusCoordinateMap (R := ℤ) D.coordinateWeight)).app
            (CommAlgCat.of ℤ HT) qT)
      rw [hsymm, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at hz
      exact hz
  exact le_antisymm hle hge

/-- Injective algebra homomorphism `α : D.coordRing →ₐ[ℤ] BigCellRing t ℤ`. -/
noncomputable def bigCellHom : D.coordRing →ₐ[ℤ] BigCellRing t ℤ :=
  Ideal.Quotient.liftₐ D.definingIdeal.toIdeal D.bigCellAmbientHom fun _ hx =>
    RingHom.mem_ker.mp (D.definingIdeal_toIdeal_eq_ker_bigCellAmbientHom ▸ hx)

theorem bigCellHom_mkQuotient (x : GeneralLinear.coordinateHopfAlgebra ℤ D.dim) :
    D.bigCellHom ((CommHopfAlgCat.mkQuotient _ D.definingIdeal).hom x) =
      D.bigCellAmbientHom x := by
  rw [CommHopfAlgCat.mkQuotient_apply]
  rfl

theorem bigCellHom_injective : Function.Injective D.bigCellHom := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.eq, D.definingIdeal_toIdeal_eq_ker_bigCellAmbientHom, RingHom.mem_ker, map_sub]
  exact sub_eq_zero.mpr hab

theorem isDomain_coordRing : IsDomain D.coordRing := by
  let _ := isDomain_bigCellRing t ℤ
  exact Function.Injective.isDomain D.bigCellHom.toRingHom D.bigCellHom_injective

theorem charZero_coordRing : CharZero D.coordRing := by
  let _ := isDomain_bigCellRing t ℤ
  let _ := charZero_bigCellRing t ℤ
  refine ⟨fun m n h => ?_⟩
  have h' : (m : BigCellRing t ℤ) = n := by
    simpa only [map_natCast] using congrArg D.bigCellHom h
  exact Nat.cast_injective h'

/-- The universal point `g_univ ∈ D.points D.coordRing`. -/
noncomputable def univPoint : D.points D.coordRing :=
  (D.pointsPresentation (CommAlgCat.of ℤ D.coordRing)).mulEquiv
    (toConv (AlgHom.id ℤ D.coordRing))

/-- The product of leading weight-block minors `Δ ∈ D.coordRing`. -/
noncomputable def bigCellDenom : D.coordRing :=
  (CommHopfAlgCat.mkQuotient _ D.definingIdeal).hom
    (GeneralLinear.coordinateHopfAlgebraAlgEquiv ℤ D.dim
      (GeneralLinear.coordinateRingMap ℤ D.dim
        (GeneralLinear.blockBigCellDenominator ℤ D.weightRankFun)))

/-- Evaluating `D.bigCellDenom` at the coordinate homomorphism of `g : D.points A` gives the
product of the leading weight-block minors of `g`. -/
theorem eval_bigCellDenom {A : Type v} [CommRing A] [Algebra ℤ A] (g : D.points A) :
    ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv D.bigCellDenom =
      ∏ i : Fin D.dim,
        (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
            fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
  have hq := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
    (D.pointsPresentation (CommAlgCat.of ℤ A)) g
  have h1 : ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv D.bigCellDenom =
      ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
        (g : Matrix.GeneralLinearGroup (Fin D.dim) A)).ofConv
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv ℤ D.dim
          (GeneralLinear.coordinateRingMap ℤ D.dim
            (GeneralLinear.blockBigCellDenominator ℤ D.weightRankFun))) := by
    rw [← hq, bigCellDenom, CommHopfAlgCat.quotientPointsHom_apply_apply,
      CommHopfAlgCat.mkQuotient_apply]
  rw [h1, GeneralLinear.pointsMulEquiv_symm_apply,
    GeneralLinear.generalLinearToPoint_coordinateRingMap]
  exact GeneralLinear.aeval_blockBigCellDenominator (R := ℤ) (b := D.weightRankFun) _

theorem isUnit_bigCellHom_bigCellDenom : IsUnit (D.bigCellHom D.bigCellDenom) := by
  have h1 : D.bigCellHom D.bigCellDenom =
      ∏ i : Fin D.dim,
        (((D.gBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
          Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)).toSquareBlockProp
            fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
    rw [bigCellDenom, D.bigCellHom_mkQuotient]
    have hev := D.eval_bigCellDenom (D.gBig ℤ)
    have hq := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
      (D.pointsPresentation (CommAlgCat.of ℤ (BigCellRing t ℤ))) (D.gBig ℤ)
    rw [← hev]
    change ((GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm
      (D.gBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ))).ofConv _ = _
    rw [← hq, bigCellDenom, CommHopfAlgCat.quotientPointsHom_apply_apply,
      CommHopfAlgCat.mkQuotient_apply]
  rw [h1, IsUnit.prod_univ_iff]
  intro i
  have hldu : ((D.gBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
      Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) =
      ((D.uNegBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) *
      ((D.tBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) *
      ((D.uPosBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) := rfl
  have hdet := Matrix.det_toSquareBlockProp_blockLDU
    (D := ((D.tBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
      Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)))
    (p := fun j => D.weightRankFun j ≤ D.weightRankFun i)
    (D.negativePoints_blockUnitriangular_toDual _ (D.uNegBig_mem_negativePoints ℤ))
    (D.positivePoints_blockUnitriangular _ (D.uPosBig_mem_positivePoints ℤ))
    (fun _ _ h₁ h₂ => h₁.trans h₂)
  rw [hldu, hdet]
  have hdiag : (((D.tBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
      Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)).toSquareBlockProp
        fun j => D.weightRankFun j ≤ D.weightRankFun i) =
      Matrix.diagonal fun j =>
        (torusCharacter (bigCellTorusUnit t ℤ) (D.coordinateWeight j.1) : BigCellRing t ℤ) := by
    ext a b
    simp [Matrix.toSquareBlockProp, tBig, Matrix.diagonal, Subtype.ext_iff]
  rw [hdiag, Matrix.det_diagonal, IsUnit.prod_univ_iff]
  intro j
  exact (torusCharacter (bigCellTorusUnit t ℤ) (D.coordinateWeight j.1)).isUnit

/-- The localization `D.coordRing[1 / Δ]` as a dedicated definition so its `ℤ`-algebra
structure is `Ring.toIntAlgebra` with no `OreLocalization.instAlgebra` diamond. -/
def BigCellLoc : Type :=
  Localization.Away D.bigCellDenom

noncomputable instance instCommRingBigCellLoc : CommRing D.BigCellLoc :=
  inferInstanceAs (CommRing (Localization.Away D.bigCellDenom))

noncomputable instance instAlgebraCoordRingBigCellLoc : Algebra D.coordRing D.BigCellLoc :=
  inferInstanceAs (Algebra D.coordRing (Localization.Away D.bigCellDenom))

instance instIsLocalizationAwayBigCellLoc :
    IsLocalization.Away D.bigCellDenom D.BigCellLoc :=
  inferInstanceAs (IsLocalization.Away D.bigCellDenom (Localization.Away D.bigCellDenom))

instance instIsScalarTowerIntBigCellLoc :
    @IsScalarTower ℤ D.coordRing D.BigCellLoc
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun n => by simp only [eq_intCast, map_intCast]

/-- **Step B**: The localization of `D.coordRing` at `D.bigCellDenom` is canonically isomorphic to
`BigCellRing t ℤ`. -/
noncomputable def bigCellLocEquiv :
    D.BigCellLoc ≃ₐ[ℤ] BigCellRing t ℤ := by
  let Rloc := D.BigCellLoc
  let αloc : Rloc →ₐ[ℤ] BigCellRing t ℤ :=
    IsLocalization.Away.liftAlgHom D.bigCellDenom (f := D.bigCellHom)
      D.isUnit_bigCellHom_bigCellDenom
  have hαloc_inj : Function.Injective αloc := by
    intro x y hxy
    obtain ⟨⟨a, s₁⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers D.bigCellDenom) x
    obtain ⟨⟨b, s₂⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers D.bigCellDenom) y
    have hαeq (c : D.coordRing) : αloc (algebraMap D.coordRing Rloc c) = D.bigCellHom c :=
      IsLocalization.Away.lift_eq (S := Rloc) D.bigCellDenom D.isUnit_bigCellHom_bigCellDenom c
    have hmul : D.bigCellHom (a * s₂.1) = D.bigCellHom (b * s₁.1) := by
      have ha : αloc (IsLocalization.mk' Rloc a s₁) *
          αloc (algebraMap D.coordRing Rloc s₁.1) =
          αloc (algebraMap D.coordRing Rloc a) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      have hb : αloc (IsLocalization.mk' Rloc b s₂) *
          αloc (algebraMap D.coordRing Rloc s₂.1) =
          αloc (algebraMap D.coordRing Rloc b) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      rw [← hαeq, ← hαeq, map_mul, map_mul, map_mul, map_mul, ← ha, ← hb, hxy]; ring
    have hab : a * s₂.1 = b * s₁.1 := D.bigCellHom_injective hmul
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm s₁.1, mul_comm s₂.1, hab])
  -- Universal point over `Rloc` has unit leading weight-block minors.
  let gLoc : D.points Rloc :=
    (D.pointsPresentation (CommAlgCat.of ℤ D.coordRing)).map (D.pointsPresentation Rloc)
      (algebraMap D.coordRing Rloc) D.univPoint
  have hmin_loc (i : Fin D.dim) :
      IsUnit (((gLoc : Matrix.GeneralLinearGroup (Fin D.dim) Rloc) :
        Matrix (Fin D.dim) (Fin D.dim) Rloc).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
    have hprod : ∏ k : Fin D.dim,
        (((gLoc : Matrix.GeneralLinearGroup (Fin D.dim) Rloc) :
          Matrix (Fin D.dim) (Fin D.dim) Rloc).toSquareBlockProp
            fun j => D.weightRankFun j ≤ D.weightRankFun k).det =
        algebraMap D.coordRing Rloc D.bigCellDenom := by
      have hev := D.eval_bigCellDenom gLoc
      have hmap_pt : (D.pointsPresentation (CommAlgCat.of ℤ Rloc)).mulEquiv.symm gLoc =
          toConv (IsScalarTower.toAlgHom ℤ D.coordRing Rloc) := by
        apply (D.pointsPresentation (CommAlgCat.of ℤ Rloc)).mulEquiv.injective
        rw [MulEquiv.apply_symm_apply]
        have hnat := GeneralLinear.IntegralPointsPresentation.mulEquiv_mapPoints
          (D.pointsPresentation (CommAlgCat.of ℤ D.coordRing))
          (D.pointsPresentation (CommAlgCat.of ℤ Rloc))
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℤ D.coordRing Rloc))
          (toConv (AlgHom.id ℤ D.coordRing))
        have hmp : HopfAlgebra.mapPoints
            (H := CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
              D.definingIdeal)
            (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℤ D.coordRing Rloc))
            (toConv (AlgHom.id ℤ D.coordRing)) =
            toConv (IsScalarTower.toAlgHom ℤ D.coordRing Rloc) := by
          rw [HopfAlgebra.mapPoints_apply]; simp
        rw [hmp] at hnat; exact hnat.symm
      rw [hmap_pt] at hev; exact hev.symm
    have hunit_prod : IsUnit (∏ k : Fin D.dim,
        (((gLoc : Matrix.GeneralLinearGroup (Fin D.dim) Rloc) :
          Matrix (Fin D.dim) (Fin D.dim) Rloc).toSquareBlockProp
            fun j => D.weightRankFun j ≤ D.weightRankFun k).det) := by
      rw [hprod]; exact IsLocalization.Away.algebraMap_isUnit D.bigCellDenom
    exact (IsUnit.prod_univ_iff.mp hunit_prod) i
  -- Block LDU factors of `gLoc` in `Rloc`.
  let fBig := GeneralLinear.blockBigCellEval (R := ℤ) (b := D.weightRankFun)
    ((gLoc : Matrix.GeneralLinearGroup (Fin D.dim) Rloc) : Matrix (Fin D.dim) (Fin D.dim) Rloc)
    hmin_loc
  let Lloc := (GeneralLinear.blockBigCellLower ℤ D.weightRankFun).map fBig
  let Dloc := (GeneralLinear.blockBigCellDiag ℤ D.weightRankFun).map fBig
  let Uloc := (GeneralLinear.blockBigCellUpper ℤ D.weightRankFun).map fBig
  have hgLoc_map : ((gLoc : Matrix.GeneralLinearGroup (Fin D.dim) Rloc) :
      Matrix (Fin D.dim) (Fin D.dim) Rloc).map αloc =
      ((D.gBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) := by
    have hnat := GeneralLinear.IntegralPointsPresentation.mulEquiv_mapPoints
      (D.pointsPresentation (CommAlgCat.of ℤ D.coordRing))
      (D.pointsPresentation (CommAlgCat.of ℤ (BigCellRing t ℤ)))
      (CommAlgCat.ofHom D.bigCellHom) (toConv (AlgHom.id ℤ D.coordRing))
    have hgB : (D.pointsPresentation (CommAlgCat.of ℤ D.coordRing)).map
        (D.pointsPresentation (CommAlgCat.of ℤ (BigCellRing t ℤ)))
        D.bigCellHom.toRingHom D.univPoint = D.gBig ℤ := by
      rw [univPoint]
      have hmp : HopfAlgebra.mapPoints
          (H := CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
            D.definingIdeal)
          (CommAlgCat.ofHom D.bigCellHom) (toConv (AlgHom.id ℤ D.coordRing)) =
          toConv D.bigCellHom := by
        rw [HopfAlgebra.mapPoints_apply]; simp
      rw [hmp] at hnat
      have hnat' : (D.pointsPresentation (CommAlgCat.of ℤ D.coordRing)).map
          (D.pointsPresentation (CommAlgCat.of ℤ (BigCellRing t ℤ)))
          D.bigCellHom.toRingHom
          ((D.pointsPresentation (CommAlgCat.of ℤ D.coordRing)).mulEquiv
            (toConv (AlgHom.id ℤ D.coordRing))) =
          (D.pointsPresentation (CommAlgCat.of ℤ (BigCellRing t ℤ))).mulEquiv
            (toConv D.bigCellHom) := hnat.symm
      rw [hnat']
      apply Subtype.ext
      rw [GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply]
      apply (GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm.injective
      rw [MulEquiv.symm_apply_apply]
      apply WithConv.ofConv_injective; ext x
      rw [CommHopfAlgCat.quotientPointsHom_apply_apply, ← CommHopfAlgCat.mkQuotient_apply]
      exact D.bigCellHom_mkQuotient x
    have hcomp := GeneralLinear.IntegralPointsPresentation.map_comp
      (D.pointsPresentation (CommAlgCat.of ℤ D.coordRing)) (D.pointsPresentation Rloc)
      (D.pointsPresentation (CommAlgCat.of ℤ (BigCellRing t ℤ)))
      (algebraMap D.coordRing Rloc) αloc.toRingHom
    have hα_comp : αloc.toRingHom.comp (algebraMap D.coordRing Rloc) = D.bigCellHom.toRingHom :=
      IsLocalization.Away.lift_comp (S := Rloc) D.bigCellDenom D.isUnit_bigCellHom_bigCellDenom
    rw [hα_comp] at hcomp
    have hpt : (D.pointsPresentation Rloc).map
        (D.pointsPresentation (CommAlgCat.of ℤ (BigCellRing t ℤ)))
        αloc.toRingHom gLoc = D.gBig ℤ := by
      have := congrArg (fun f => f D.univPoint) hcomp.symm
      simpa only [MonoidHom.comp_apply, gLoc, hgB] using this
    ext r c
    have hrc := congrArg (fun g : D.points (BigCellRing t ℤ) =>
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) r c) hpt
    rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply] at hrc
    exact hrc
  have hfac_loc : ((gLoc : Matrix.GeneralLinearGroup (Fin D.dim) Rloc) :
      Matrix (Fin D.dim) (Fin D.dim) Rloc) = Lloc * Dloc * Uloc := by
    have h0 := open GeneralLinear in
      blockBigCellMatrix_eq_blockBigCellLower_mul_blockBigCellDiag_mul_blockBigCellUpper
        ℤ D.weightRankFun
    simpa [Lloc, Dloc, Uloc, Matrix.map_mul, GeneralLinear.map_blockBigCellMatrix, fBig] using
      congrArg (fun M => M.map fBig) h0
  have hDloc_det : IsUnit Dloc.det := by
    rw [show Dloc = fBig.toRingHom.mapMatrix
      (GeneralLinear.blockBigCellDiag ℤ D.weightRankFun) from rfl, ← RingHom.map_det]
    exact (GeneralLinear.isUnit_det_blockBigCellDiag ℤ D.weightRankFun).map fBig
  have hLDU_eq :
      Lloc.map αloc = ((D.uNegBig ℤ :
        Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) ∧
      Dloc.map αloc = ((D.tBig ℤ : Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) ∧
      Uloc.map αloc = ((D.uPosBig ℤ :
        Matrix.GeneralLinearGroup (Fin D.dim) (BigCellRing t ℤ)) :
        Matrix (Fin D.dim) (Fin D.dim) (BigCellRing t ℤ)) := by
    refine Matrix.eq_of_blockLDU_eq
      (((GeneralLinear.blockUnitriangular_blockBigCellLower ℤ D.weightRankFun).map fBig).map
        αloc)
      (((GeneralLinear.blockTriangular_blockBigCellDiag ℤ D.weightRankFun).map fBig).map αloc)
      (((GeneralLinear.blockTriangular_blockBigCellDiag_toDual ℤ D.weightRankFun).map fBig).map
        αloc)
      (((GeneralLinear.blockUnitriangular_blockBigCellUpper ℤ D.weightRankFun).map fBig).map
        αloc)
      (D.negativePoints_blockUnitriangular_toDual _ (D.uNegBig_mem_negativePoints ℤ))
      (D.torusPoints_blockTriangular _ _)
      (D.torusPoints_blockTriangular_toDual _ _)
      (D.positivePoints_blockUnitriangular _ (D.uPosBig_mem_positivePoints ℤ))
      (by
        rw [show Dloc.map αloc = αloc.toRingHom.mapMatrix Dloc from rfl, ← RingHom.map_det]
        exact hDloc_det.map αloc) ?_
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← hfac_loc, hgLoc_map]; rfl
  -- Deduce `Dloc` is diagonal with unit diagonal entries in `Rloc`.
  have hDloc_diag : Dloc = Matrix.diagonal fun j => Dloc j j := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · rw [Matrix.diagonal_apply_ne _ hrc]
      apply hαloc_inj; rw [map_zero]
      simpa [tBig, D.torusPoints_apply_matrix, hrc] using congrArg (fun M => M r c) hLDU_eq.2.1
  have hDloc_unit (j : Fin D.dim) : IsUnit (Dloc j j) := by
    have hdet := hDloc_det
    rw [hDloc_diag, Matrix.det_diagonal, IsUnit.prod_univ_iff] at hdet
    exact hdet j
  -- Prove `αloc` is surjective by exhibiting preimages of all root and torus generators.
  have hαloc_surj : Function.Surjective αloc := by
    have hroot_mem (γ : Fin t.numRoots) : bigCellRootVar t ℤ γ ∈ αloc.range := by
      rcases mem_posRoots_or_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) γ with
          hpos | hneg
      · refine ⟨D.peelRootCoords D.sortedPosRoots Uloc γ, ?_⟩
        rw [D.map_peelRootCoords αloc.toRingHom]
        change D.peelRootCoords D.sortedPosRoots (Uloc.map αloc) γ = _
        rw [hLDU_eq.2.2]
        exact D.peelRootCoords_sortedPosRoots_prod (bigCellRootVar t ℤ) γ hpos
      · refine ⟨D.peelRootCoords D.sortedNegRoots Lloc γ, ?_⟩
        rw [D.map_peelRootCoords αloc.toRingHom]
        change D.peelRootCoords D.sortedNegRoots (Lloc.map αloc) γ = _
        rw [hLDU_eq.1]
        exact D.peelRootCoords_sortedNegRoots_prod (bigCellRootVar t ℤ) γ hneg
    have htor_mem (k : Fin t.rank) :
        (bigCellTorusUnit t ℤ k : BigCellRing t ℤ) ∈ αloc.range ∧
        (((bigCellTorusUnit t ℤ k)⁻¹ : (BigCellRing t ℤ)ˣ) :
          BigCellRing t ℤ) ∈ αloc.range := by
      let dU : Fin D.dim → Rlocˣ := fun j => (hDloc_unit j).unit
      let sLoc : Fin t.rank → Rlocˣ := D.extractTorusCoord dU
      have hsLoc_map :
          Units.map αloc.toRingHom.toMonoidHom (sLoc k) = bigCellTorusUnit t ℤ k := by
        rw [D.map_extractTorusCoord αloc.toRingHom]
        have hd_eq : (fun j => Units.map αloc.toRingHom.toMonoidHom (dU j)) =
            fun j => torusCharacter (bigCellTorusUnit t ℤ) (D.coordinateWeight j) := by
          funext j; apply Units.ext
          simpa [dU, tBig, D.torusPoints_apply_matrix] using congrArg (fun M => M j j) hLDU_eq.2.1
        rw [hd_eq]
        exact congrFun (D.extractTorusCoord_torusCharacter (bigCellTorusUnit t ℤ)) k
      refine ⟨⟨(sLoc k : Rloc), congrArg Units.val hsLoc_map⟩,
        ⟨(((sLoc k)⁻¹ : Rlocˣ) : Rloc), ?_⟩⟩
      simpa using congrArg (fun u : (BigCellRing t ℤ)ˣ => ((u⁻¹ : (BigCellRing t ℤ)ˣ) :
        BigCellRing t ℤ)) hsLoc_map
    have hpoly_mem (p : MvPolynomial (Fin t.numRoots ⊕ Fin t.rank) ℤ) :
        algebraMap _ (BigCellRing t ℤ) p ∈ αloc.range := by
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨algebraMap ℤ Rloc a, by simp⟩
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p v hp =>
        rw [map_mul]; refine mul_mem hp ?_
        cases v with
        | inl γ => exact hroot_mem γ
        | inr k => exact (htor_mem k).1
    have hinv_prod (n : ℕ) :
        (IsLocalization.Away.invSelf (S := BigCellRing t ℤ) (bigCellTorusProd t ℤ)) ^ n ∈
          αloc.range := by
      refine pow_mem ?_ n
      have hprod_inv :
          IsLocalization.Away.invSelf (S := BigCellRing t ℤ) (bigCellTorusProd t ℤ) =
          ∏ k : Fin t.rank,
            (((bigCellTorusUnit t ℤ k)⁻¹ : (BigCellRing t ℤ)ˣ) : BigCellRing t ℤ) := by
        apply (IsLocalization.Away.algebraMap_isUnit
          (S := BigCellRing t ℤ) (bigCellTorusProd t ℤ)).mul_left_cancel
        rw [IsLocalization.Away.mul_invSelf, bigCellTorusProd, map_prod,
          ← Finset.prod_mul_distrib]
        exact (Finset.prod_eq_one fun k _ => by
          rw [← coe_bigCellTorusUnit, Units.mul_inv]).symm
      rw [hprod_inv]
      exact prod_mem fun k _ => (htor_mem k).2
    intro y
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers (bigCellTorusProd t ℤ)) y
    obtain ⟨n, hn⟩ := m.2
    have hmk : IsLocalization.mk' (BigCellRing t ℤ) p m =
        algebraMap _ (BigCellRing t ℤ) p *
          (IsLocalization.Away.invSelf (S := BigCellRing t ℤ) (bigCellTorusProd t ℤ)) ^ n := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, ← hn, map_pow, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf,
        one_pow, mul_one]
    dsimp only; rw [hmk]
    exact mul_mem (hpoly_mem p) (hinv_prod n)
  exact AlgEquiv.ofBijective αloc ⟨hαloc_inj, hαloc_surj⟩

@[simp]
theorem bigCellLocEquiv_algebraMap (x : D.coordRing) :
    D.bigCellLocEquiv (algebraMap D.coordRing D.BigCellLoc x) = D.bigCellHom x := by
  dsimp only [bigCellLocEquiv, AlgEquiv.coe_ofBijective]
  exact IsLocalization.Away.lift_eq (S := D.BigCellLoc) D.bigCellDenom
    D.isUnit_bigCellHom_bigCellDenom x

/-- **Universal Big-Cell Factorization over EVERY commutative ring `A`**: any `g : D.points A`
whose leading weight-block minors are units factors as `uNeg * D.torusPoints A s * uPos`. -/
theorem exists_bigCell_factorization_of_isUnit_leading_minors {A : Type v} [CommRing A]
    (g : D.points A)
    (hmin : ∀ i : Fin D.dim,
      IsUnit (((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det) :
    ∃ uNeg ∈ D.negativePoints A, ∃ s : Fin t.rank → Aˣ, ∃ uPos ∈ D.positivePoints A,
      g = uNeg * D.torusPoints A s * uPos := by
  let φ : D.coordRing →ₐ[ℤ] A :=
    ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
  have hunit : IsUnit (φ D.bigCellDenom) := by
    rw [show φ D.bigCellDenom = _ from D.eval_bigCellDenom g]
    exact IsUnit.prod_univ_iff.mpr hmin
  let ψ : D.BigCellLoc →ₐ[ℤ] A :=
    IsLocalization.Away.liftAlgHom D.bigCellDenom (S := D.BigCellLoc) (f := φ) hunit
  let θ : BigCellRing t ℤ →ₐ[ℤ] A := ψ.comp D.bigCellLocEquiv.symm.toAlgHom
  have hθ_comp : θ.comp D.bigCellHom = φ := by
    ext x
    change ψ (D.bigCellLocEquiv.symm (D.bigCellHom x)) = φ x
    rw [← D.bigCellLocEquiv_algebraMap, AlgEquiv.symm_apply_apply]
    exact IsLocalization.Away.lift_eq (S := D.BigCellLoc) D.bigCellDenom hunit x
  have hθ_map : (D.pointsPresentation (BigCellRing t ℤ)).map (D.pointsPresentation A)
      θ.toRingHom (D.gBig ℤ) = g := by
    apply Subtype.ext
    apply (GeneralLinear.pointsMulEquiv (R := ℤ) D.dim).symm.injective
    apply WithConv.ofConv_injective
    rw [← D.comp_bigCellAmbientHom_eq_symm_map θ]
    have hq := GeneralLinear.IntegralPointsPresentation.quotientPointsHom_mulEquiv_symm
      (D.pointsPresentation (CommAlgCat.of ℤ A)) g
    rw [← hq]; ext x
    have hx := congrArg (fun f : D.coordRing →ₐ[ℤ] A =>
      f ((CommHopfAlgCat.mkQuotient _ D.definingIdeal).hom x)) hθ_comp
    rw [AlgHom.comp_apply, CommHopfAlgCat.quotientPointsHom_apply_apply,
      ← D.bigCellHom_mkQuotient]
    exact hx
  let u : Fin t.numRoots → A := fun γ => θ (bigCellRootVar t ℤ γ)
  let s : Fin t.rank → Aˣ := fun k =>
    Units.map θ.toRingHom.toMonoidHom (bigCellTorusUnit t ℤ k)
  have hθ_eq : θ = evalBigCell t u s := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (bigCellTorusProd t ℤ))
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · rintro (γ | k)
      · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom]
        exact (evalBigCell_bigCellRootVar t u s γ).symm
      · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, ← coe_bigCellTorusUnit]
        exact (congrArg Units.val (evalBigCell_bigCellTorusUnit t u s k)).symm
  rw [hθ_eq, D.map_gBig_evalBigCell] at hθ_map
  refine ⟨(D.sortedNegRoots.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod,
    Subgroup.list_prod_mem _ (fun x hx => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
      exact D.rootSubgroupPoints_mem_negativePoints A ((D.mem_sortedNegRoots_iff γ).mp hγ) _),
    s,
    (D.sortedPosRoots.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod,
    Subgroup.list_prod_mem _ (fun x hx => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
      exact D.positivePoints_le_iff.mp le_rfl γ ((D.mem_sortedPosRoots_iff γ).mp hγ) _),
    hθ_map.symm⟩

/-- Uniqueness of big-cell factorization over any commutative ring `A`. -/
theorem bigCell_factorization_unique {A : Type v} [CommRing A]
    {uNeg₁ uNeg₂ : D.points A} (hN₁ : uNeg₁ ∈ D.negativePoints A)
    (hN₂ : uNeg₂ ∈ D.negativePoints A)
    {s₁ s₂ : Fin t.rank → Aˣ}
    {uPos₁ uPos₂ : D.points A} (hP₁ : uPos₁ ∈ D.positivePoints A)
    (hP₂ : uPos₂ ∈ D.positivePoints A)
    (heq : uNeg₁ * D.torusPoints A s₁ * uPos₁ = uNeg₂ * D.torusPoints A s₂ * uPos₂) :
    uNeg₁ = uNeg₂ ∧ s₁ = s₂ ∧ uPos₁ = uPos₂ := by
  have hmat := congrArg (fun g : D.points A =>
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) heq
  obtain ⟨hN, hT, hP⟩ := Matrix.eq_of_blockLDU_eq
    (D.negativePoints_blockUnitriangular_toDual A hN₁)
    (D.torusPoints_blockTriangular A s₁)
    (D.torusPoints_blockTriangular_toDual A s₁)
    (D.positivePoints_blockUnitriangular A hP₁)
    (D.negativePoints_blockUnitriangular_toDual A hN₂)
    (D.torusPoints_blockTriangular A s₂)
    (D.torusPoints_blockTriangular_toDual A s₂)
    (D.positivePoints_blockUnitriangular A hP₂)
    (Matrix.isUnits_det_units _) hmat
  have hs : s₁ = s₂ := by
    have hd : (fun j => torusCharacter s₁ (D.coordinateWeight j)) =
        fun j => torusCharacter s₂ (D.coordinateWeight j) := by
      funext j; apply Units.ext
      simpa [D.torusPoints_apply_matrix] using congrArg (fun M => M j j) hT
    rw [← D.extractTorusCoord_torusCharacter s₁,
      ← D.extractTorusCoord_torusCharacter s₂, hd]
  exact ⟨Subtype.ext (Units.ext hN), hs, Subtype.ext (Units.ext hP)⟩

end BigCellIso

end ChevalleyDatum

end TauCeti.DynkinType
