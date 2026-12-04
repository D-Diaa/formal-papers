module

public import PaperLib.AlgebraicTopology.Cellular.Coefficients
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo

/-!
# The Cellular Bockstein Long Exact Sequence

This module proves that in an abelian category satisfying Grothendieck's `AB4` axiom, every short
exact sequence of coefficient objects induces a short exact sequence of cellular chain complexes,
yielding the cellular Bockstein connecting homomorphisms and long exact homology sequence natural
with respect to cellular maps and morphisms of short exact coefficient sequences. As an example on
two-dimensional real projective space `ℝP²`, it shows that the cellular differential `d_2` is
nonzero over `ℤ` yet zero over `ℤ/2ℤ`, and that the degree-`2` cellular Bockstein homomorphism
for `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2ℤ ⟶ 0` is an isomorphism between nontrivial two-element modules.

## Main declarations

- `TauCeti.cellularChainComplexCoeffShortComplex`,
  `TauCeti.shortExact_cellularChainComplexCoeffShortComplex`: short exactness of cellular chain
  complexes associated to short exact coefficient sequences in `AB4` abelian categories.
- `TauCeti.cellularHomologyBockstein`, `TauCeti.comp_cellularHomologyBockstein`,
  `TauCeti.cellularHomologyBockstein_comp`, `TauCeti.cellularHomologyBockstein_exact₁`,
  `TauCeti.cellularHomologyBockstein_exact₂`, `TauCeti.cellularHomologyBockstein_exact₃`,
  `TauCeti.cellularHomologyBockstein_naturality`,
  `TauCeti.cellularHomologyBockstein_coeff_naturality`: cellular Bockstein connecting homomorphisms,
  long exactness, and naturality.
- `TauCeti.intModTwoShortComplex`, `TauCeti.intModTwoShortComplex_shortExact`,
  `TauCeti.RealProjectiveSpace.instNontrivialRealProjectiveSpaceTwo`,
  `TauCeti.RealProjectiveSpace.cellularChainComplex_d_two_one_int_ne_zero`,
  `TauCeti.RealProjectiveSpace.cellularChainComplex_d_two_one_zmod_two_eq_zero`,
  `TauCeti.RealProjectiveSpace.cellularHomologyOneIntLinearEquiv`,
  `TauCeti.RealProjectiveSpace.cellularHomologyTwoModTwoLinearEquiv`,
  `TauCeti.RealProjectiveSpace.nontrivial_cellularHomology_one_int`,
  `TauCeti.RealProjectiveSpace.nontrivial_cellularHomology_two_mod_two`,
  `TauCeti.RealProjectiveSpace.isIso_cellularHomologyBockstein_two_mod_two`: `ℝP²` computation
  of the mod-`2` Bockstein isomorphism.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Topology Topology.RelCWComplex
  HomologicalComplex

universe w v u

namespace TauCeti

/-! ### The cellular Bockstein long exact sequence -/

section CellularBockstein

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- The sequence of cellular chain complexes
`C_*^{\mathrm{cell}}(C, D; S.X₁) ⟶ C_*^{\mathrm{cell}}(C, D; S.X₂) ⟶
C_*^{\mathrm{cell}}(C, D; S.X₃)` associated to a short complex `S` of coefficient objects in `A`. -/
public abbrev cellularChainComplexCoeffShortComplex (S : ShortComplex A) :
    ShortComplex (ChainComplex A ℕ) :=
  S.map (cellularChainComplexCoeffFunctor C)

section AB4

variable [AB4OfSize.{w} A]

/-- In an `AB4` abelian category, every short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
coefficients induces a short exact sequence of cellular chain complexes. -/
public theorem shortExact_cellularChainComplexCoeffShortComplex {S : ShortComplex A}
    (hS : S.ShortExact) :
    (cellularChainComplexCoeffShortComplex C S).ShortExact := by
  apply shortExact_of_degreewise_shortExact; intro n
  have hSigma : (ShortComplex.mk
      (Limits.Sigma.map (fun _ : cell C n ↦ S.f))
      (Limits.Sigma.map (fun _ : cell C n ↦ S.g))
      (by refine Sigma.hom_ext _ _ fun _ ↦ ?_; simp)).ShortExact := by
    let F : A ⥤ A := Functor.const (Discrete (cell C n)) ⋙ colim
    convert hS.map_of_exact F using 1
    rfl
  let eChain : (cellularChainComplexCoeffShortComplex C S).map (eval A (.down ℕ) n) ≅
      ShortComplex.mk (Limits.Sigma.map (fun _ : cell C n ↦ S.f))
        (Limits.Sigma.map (fun _ : cell C n ↦ S.g))
        (by refine Sigma.hom_ext _ _ fun _ ↦ ?_; simp) :=
    ShortComplex.isoMk
      (eqToIso (cellularChainComplex_X C S.X₁ n) ≪≫ cellularChainGroupIso C S.X₁ n)
      (eqToIso (cellularChainComplex_X C S.X₂ n) ≪≫ cellularChainGroupIso C S.X₂ n)
      (eqToIso (cellularChainComplex_X C S.X₃ n) ≪≫ cellularChainGroupIso C S.X₃ n)
      (by
        dsimp
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          cellularChainGroupCoeffMap_comp_cellularChainGroupIso_hom])
      (by
        dsimp
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          cellularChainGroupCoeffMap_comp_cellularChainGroupIso_hom])
  exact ShortComplex.shortExact_of_iso eChain.symm hSigma

/-- The **cellular Bockstein homomorphism**
`β_n : H_n^{\mathrm{cell}}(C, D; S.X₃) ⟶ H_m^{\mathrm{cell}}(C, D; S.X₁)` (`m + 1 = n`) associated
to a short exact sequence `S` of coefficients. -/
@[expose]
public def cellularHomologyBockstein {S : ShortComplex A} (hS : S.ShortExact) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (cellularChainComplex C S.X₃).homology n ⟶ (cellularChainComplex C S.X₁).homology m :=
  (shortExact_cellularChainComplexCoeffShortComplex C hS).δ n m (by simpa)

/-- Definitional unfolding of `TauCeti.cellularHomologyBockstein`. -/
public lemma cellularHomologyBockstein_def {S : ShortComplex A} (hS : S.ShortExact) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    cellularHomologyBockstein C hS n m h =
      (shortExact_cellularChainComplexCoeffShortComplex C hS).δ n m (by simpa) :=
  rfl

/-- Composing `H_n(C_*^{\mathrm{cell}}(C, D; S.g))` with the cellular Bockstein homomorphism
`β_n` vanishes. -/
@[reassoc (attr := simp)]
public lemma comp_cellularHomologyBockstein {S : ShortComplex A} (hS : S.ShortExact) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    homologyMap (cellularChainComplexCoeffMap C S.g) n ≫
        cellularHomologyBockstein C hS n m h = 0 :=
  (shortExact_cellularChainComplexCoeffShortComplex C hS).comp_δ n m (by simpa)

/-- Composing the cellular Bockstein homomorphism `β_n` with `H_m(C_*^{\mathrm{cell}}(C, D; S.f))`
vanishes. -/
@[reassoc (attr := simp)]
public lemma cellularHomologyBockstein_comp {S : ShortComplex A} (hS : S.ShortExact) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    cellularHomologyBockstein C hS n m h ≫
        homologyMap (cellularChainComplexCoeffMap C S.f) m = 0 :=
  (shortExact_cellularChainComplexCoeffShortComplex C hS).δ_comp n m (by simpa)

/-- Exactness of the cellular Bockstein sequence at `H_m^{\mathrm{cell}}(C, D; S.X₁)`. -/
public theorem cellularHomologyBockstein_exact₁ {S : ShortComplex A} (hS : S.ShortExact) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (cellularHomologyBockstein_comp C hS n m h)).Exact :=
  (shortExact_cellularChainComplexCoeffShortComplex C hS).homology_exact₁ n m (by simpa)

/-- Exactness of the cellular Bockstein sequence at `H_n^{\mathrm{cell}}(C, D; S.X₂)`. -/
public theorem cellularHomologyBockstein_exact₂ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    ((cellularChainComplexCoeffShortComplex C S).map
      (homologyFunctor A (.down ℕ) n)).Exact :=
  (shortExact_cellularChainComplexCoeffShortComplex C hS).homology_exact₂ n

/-- Exactness of the cellular Bockstein sequence at `H_n^{\mathrm{cell}}(C, D; S.X₃)`. -/
public theorem cellularHomologyBockstein_exact₃ {S : ShortComplex A} (hS : S.ShortExact) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (comp_cellularHomologyBockstein C hS n m h)).Exact :=
  (shortExact_cellularChainComplexCoeffShortComplex C hS).homology_exact₃ n m (by simpa)

/-- Naturality of the cellular Bockstein homomorphism with respect to cellular maps
`f : (C, D) → (C', E)`. -/
@[reassoc]
public theorem cellularHomologyBockstein_naturality {Y : Type w} [TopologicalSpace Y] [T2Space Y]
    {E : Set Y} (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) {S : ShortComplex A} (hS : S.ShortExact) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    cellularHomologyBockstein C hS n m h ≫ homologyMap (cellularChainComplexMap C C' hf S.X₁) m =
      homologyMap (cellularChainComplexMap C C' hf S.X₃) n ≫
        cellularHomologyBockstein C' hS n m h := by
  let Φ : cellularChainComplexCoeffShortComplex C S ⟶
      cellularChainComplexCoeffShortComplex C' S :=
    { τ₁ := cellularChainComplexMap C C' hf S.X₁
      τ₂ := cellularChainComplexMap C C' hf S.X₂
      τ₃ := cellularChainComplexMap C C' hf S.X₃
      comm₁₂ := cellularChainComplexMap_comp_coeffMap C C' hf S.f
      comm₂₃ := cellularChainComplexMap_comp_coeffMap C C' hf S.g }
  exact HomologySequence.δ_naturality Φ
    (shortExact_cellularChainComplexCoeffShortComplex C hS)
    (shortExact_cellularChainComplexCoeffShortComplex C' hS) n m (by simpa)

/-- Naturality of the cellular Bockstein homomorphism with respect to morphisms `α : S ⟶ S'` of
short exact sequences of coefficients. -/
@[reassoc]
public theorem cellularHomologyBockstein_coeff_naturality {S S' : ShortComplex A}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S') (n m : ℕ)
    (h : m + 1 = n := by lia) :
    cellularHomologyBockstein C hS n m h ≫ homologyMap (cellularChainComplexCoeffMap C α.τ₁) m =
      homologyMap (cellularChainComplexCoeffMap C α.τ₃) n ≫
        cellularHomologyBockstein C hS' n m h :=
  HomologySequence.δ_naturality
    ((cellularChainComplexCoeffFunctor C).mapShortComplex.map α)
    (shortExact_cellularChainComplexCoeffShortComplex C hS)
    (shortExact_cellularChainComplexCoeffShortComplex C hS') n m (by simpa)

end AB4

end CellularBockstein

/-! ### The mod-`2` cellular Bockstein isomorphism on `ℝP²` -/

/-- The short complex `ℤ --(·2)--> ℤ --proj--> ℤ/2ℤ` in `ModuleCat.{0} ℤ`. -/
public abbrev intModTwoShortComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
    (by
      apply ModuleCat.hom_ext; ext
      have htwo : (2 : ZMod 2) = 0 := by decide
      simp [htwo])

/-- The sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2ℤ ⟶ 0` in `ModuleCat.{0} ℤ` is short exact. -/
public theorem intModTwoShortComplex_shortExact : intModTwoShortComplex.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro (a : ℤ)
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
      refine ⟨b, ?_⟩
      change (2 : ℤ) • b = a
      rw [smul_eq_mul]; exact hb.symm
    · rintro ⟨b : ℤ, rfl⟩
      change (((2 : ℤ) • b : ℤ) : ZMod 2) = 0
      have htwo : (2 : ZMod 2) = 0 := by decide
      simp [htwo]
  · intro (a : ℤ) (b : ℤ) hab
    have hab' : (2 : ℤ) • a = (2 : ℤ) • b := hab
    rw [smul_eq_mul, smul_eq_mul] at hab'
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) hab'
  · intro (a : ZMod 2)
    exact ZMod.intCast_surjective a

namespace RealProjectiveSpace

attribute [local instance] cwComplex

/-- Two-dimensional real projective space `ℝP²` is nontrivial. -/
instance instNontrivialRealProjectiveSpaceTwo : Nontrivial (RealProjectiveSpace 2) := by
  let p0 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p1 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  refine ⟨⟨mk 2 p0, mk 2 p1, fun h ↦ ?_⟩⟩
  rw [mk_eq_mk_iff] at h
  rcases h with h | h <;>
    (have h0 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
       (v : EuclideanSpace ℝ (Fin 3)) 0) h
     simp [p0, p1] at h0)

/-- On `ℝP²`, the cellular differential `d_1 : C_2^{\mathrm{cell}}(ℝP²; ℤ) ⟶
C_1^{\mathrm{cell}}(ℝP²; ℤ)` is nonzero (`±2`). -/
theorem cellularChainComplex_d_two_one_int_ne_zero :
    (cellularChainComplex (Set.univ : Set (RealProjectiveSpace 2))
      (ModuleCat.of ℤ ℤ)).d 2 1 ≠ 0 := by
  intro hd
  obtain ⟨c1⟩ := nonempty_cell_cwComplex (n := 2) (m := 1) (by omega)
  obtain ⟨c2⟩ := nonempty_cell_cwComplex (n := 2) (m := 2) (by omega)
  have hcoord := cellularChainCoord_d (Set.univ : Set (RealProjectiveSpace 2)) ℤ c1 c2
    ((cellularChainCoord _ ℤ c2).symm 1)
  rw [hd] at hcoord
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
    LinearEquiv.apply_symm_apply, one_mul] at hcoord
  rcases cellularIncidence_cwComplex_eq_two_or_eq_neg_two_of_odd (N := 2) (i := 1)
    (by decide) c1 c2 with h2 | h2 <;> omega

/-- On `ℝP²`, the mod-`2` cellular differential `d_1 : C_2^{\mathrm{cell}}(ℝP²; ℤ/2ℤ) ⟶
C_1^{\mathrm{cell}}(ℝP²; ℤ/2ℤ)` vanishes. -/
theorem cellularChainComplex_d_two_one_zmod_two_eq_zero :
    (cellularChainComplex (Set.univ : Set (RealProjectiveSpace 2))
      (ModuleCat.of (ZMod 2) (ZMod 2))).d 2 1 = 0 :=
  cellularChainComplex_d_eq_zero_of_two_eq_zero (N := 2) (k := 1) (ZMod 2) (by decide)

/-- The first integral cellular homology of `ℝP²` is isomorphic to `ℤ/2ℤ`. -/
def cellularHomologyOneIntLinearEquiv :
    ((cellularChainComplex (Set.univ : Set (RealProjectiveSpace 2))
      (ModuleCat.of ℤ ℤ)).homology 1 : ModuleCat ℤ) ≃ₗ[ℤ] ZMod 2 :=
  (have := finite_cwComplex (n := 2)
   cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) 1).toLinearEquiv ≪≫ₗ
    singularHomologyIntLinearEquivOfOdd (N := 2) (k := 1) (by decide) (by omega)

/-- The second mod-`2` cellular homology of `ℝP²` (with `ℤ`-module coefficients `ℤ/2ℤ`) is
isomorphic to `ℤ/2ℤ`. -/
def cellularHomologyTwoModTwoLinearEquiv :
    ((cellularChainComplex (Set.univ : Set (RealProjectiveSpace 2))
      (ModuleCat.of ℤ (ZMod 2))).homology 2 : ModuleCat ℤ) ≃ₗ[ℤ] ZMod 2 := by
  have := finite_cwComplex (n := 2)
  let e1 := cellularSingularHomologyIsoUniv (X := RealProjectiveSpace 2)
    (ModuleCat.of ℤ (ZMod 2)) 2
  let eUL : ModuleCat.of ℤ (ZMod 2) ≅ ModuleCat.of ℤ (ULift.{0} (ZMod 2)) :=
    AddEquiv.ulift.symm.toIntLinearEquiv.toModuleIso
  let e2 := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso eUL).app
    (TopCat.of (RealProjectiveSpace 2))
  let e3 := (TopCat.of (RealProjectiveSpace 2)).singularHomologyModTwoIso 2
  let eUL2 : ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)) ≅ ModuleCat.of (ZMod 2) (ZMod 2) :=
    ULift.moduleEquiv.toModuleIso
  let e4 := (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).mapIso
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).mapIso eUL2).app
      (TopCat.of (RealProjectiveSpace 2)))
  let hker : LinearMap.ker (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2) 2) = ⊤ := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
  let e5 := (singularHomologyLinearEquivOfEven (N := 2) (k := 2) (ZMod 2)
    (by decide) (by omega) (by omega)).trans (LinearEquiv.ofTop _ hker)
  exact ((e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).toLinearEquiv.toAddEquiv.trans e5.toAddEquiv).toIntLinearEquiv

/-- `H_1^{\mathrm{cell}}(ℝP²; ℤ)` is nontrivial (`2` elements). -/
instance nontrivial_cellularHomology_one_int :
    Nontrivial ((cellularChainComplex (Set.univ : Set (RealProjectiveSpace 2))
      (ModuleCat.of ℤ ℤ)).homology 1) :=
  cellularHomologyOneIntLinearEquiv.toEquiv.nontrivial

/-- `H_2^{\mathrm{cell}}(ℝP²; ℤ/2ℤ)` is nontrivial (`2` elements). -/
instance nontrivial_cellularHomology_two_mod_two :
    Nontrivial ((cellularChainComplex (Set.univ : Set (RealProjectiveSpace 2))
      (ModuleCat.of ℤ (ZMod 2))).homology 2) :=
  cellularHomologyTwoModTwoLinearEquiv.toEquiv.nontrivial

/-- On `ℝP²`, the degree-`2` cellular Bockstein homomorphism
`β_2 : H_2^{\mathrm{cell}}(ℝP²; ℤ/2ℤ) ⟶ H_1^{\mathrm{cell}}(ℝP²; ℤ)` associated to
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2ℤ ⟶ 0` is an isomorphism between nontrivial `2`-element modules. -/
theorem isIso_cellularHomologyBockstein_two_mod_two :
    IsIso (cellularHomologyBockstein (Set.univ : Set (RealProjectiveSpace 2))
      intModTwoShortComplex_shortExact 2 1) := by
  have := finite_cwComplex (n := 2)
  have hH2Z : IsZero ((cellularChainComplex (Set.univ : Set (RealProjectiveSpace 2))
      (ModuleCat.of ℤ ℤ)).homology 2) :=
    (isZero_singularHomology_int_of_even (N := 2) (k := 2) (by decide) (by omega)).of_iso
      (cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) 2)
  have hmono : Mono (cellularHomologyBockstein (Set.univ : Set (RealProjectiveSpace 2))
      intModTwoShortComplex_shortExact 2 1) :=
    (cellularHomologyBockstein_exact₃ (Set.univ : Set (RealProjectiveSpace 2))
      intModTwoShortComplex_shortExact 2 1).mono_g (hH2Z.eq_of_src _ _)
  have hmul2 : homologyMap (cellularChainComplexCoeffMap
      (Set.univ : Set (RealProjectiveSpace 2)) intModTwoShortComplex.f) 1 = 0 := by
    have hf2 : intModTwoShortComplex.f =
        𝟙 (ModuleCat.of ℤ ℤ) + 𝟙 (ModuleCat.of ℤ ℤ) := by
      change (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ) = _
      exact two_zsmul _
    rw [hf2, cellularChainComplexCoeffMap_add, homologyMap_add, cellularChainComplexCoeffMap_id,
      homologyMap_id]
    apply ModuleCat.hom_ext; ext x
    apply cellularHomologyOneIntLinearEquiv.injective
    simp only [ModuleCat.hom_add, ModuleCat.hom_id, ModuleCat.hom_zero,
      LinearMap.add_apply, LinearMap.id_apply, LinearMap.zero_apply, map_add, map_zero]
    exact CharTwo.add_self_eq_zero _
  have hepi : Epi (cellularHomologyBockstein (Set.univ : Set (RealProjectiveSpace 2))
      intModTwoShortComplex_shortExact 2 1) :=
    (cellularHomologyBockstein_exact₁ (Set.univ : Set (RealProjectiveSpace 2))
      intModTwoShortComplex_shortExact 2 1).epi_f hmul2
  exact isIso_of_mono_of_epi _

end RealProjectiveSpace

end TauCeti
