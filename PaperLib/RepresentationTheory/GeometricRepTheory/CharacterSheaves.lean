module

public import PaperLib.GroupTheory.Coxeter.TitsSystem.PrincipalSeries
public import PaperLib.GroupTheory.Coxeter.TitsSystem.DeligneLusztig
public import PaperLib.RepresentationTheory.GeometricRepTheory.SpringerResolution
public import PaperLib.RepresentationTheory.KottwitzModuli.KottwitzSet
public import PaperLib.RepresentationTheory.LinearGroup.FrobeniusLang
public import PaperLib.RepresentationTheory.ReductiveGroup.LinearAlgebraicGroups
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.FixedSubgroup.Lang
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import TauCeti.RepresentationTheory.Irreducible

/-!
# Finite Groups of Lie Type, Deligne–Lusztig Torsors, Unipotent Series, and Character Sheaves

Building on `PaperLib.RepresentationTheory.ReductiveGroup.LinearAlgebraicGroups`,
`PaperLib.AlgebraicGeometry.EtaleSixFunctors.PerverseICDecomposition`,
`PaperLib.RepresentationTheory.LinearGroup.FrobeniusLang`,
`PaperLib.GroupTheory.Coxeter.TitsSystem.DeligneLusztig`,
`PaperLib.GroupTheory.Coxeter.TitsSystem.PrincipalSeries`,
`PaperLib.RepresentationTheory.KottwitzModuli.KottwitzSet`,
`TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius`, and
`TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter`, this module develops finite groups
of Lie type, Lang–Steinberg torus classification, Deligne–Lusztig Lang torsors, Steinberg and
unipotent characters, Lusztig Jordan character twisting, and character-sheaf IC complexes under
standard Lean axioms:

1. **Chevalley finite groups of Lie type `G^F`, Lang map, and rational torus classes
   (`TauCeti.DynkinType.ChevalleyDatum`, `TauCeti.KottwitzSet`)**:
   Frobenius-fixed point group `lieTypeFixedSubgroup` (`G^F = G(A)^{F_{p^n}}`), tower monotonicity
   along Frobenius powers, Lang map `chevalleyLangMap` (`g \mapsto g^{-1} F(g)`) with coset fiber
   criterion, rational subfield embedding `rationalToLieTypeFixed`, and the Lang–Steinberg
   invariant `langWeylKottwitzClass` classifying `G^F`-conjugacy classes of `F`-stable tori via
   `KottwitzSet W σW` (`H^1(F, W)`).
2. **Deligne–Lusztig Lang torsor `\widetilde{X}(w) \to X(w)` (`TauCeti.TitsSystem`)**:
   well-defined coset locus `deligneLusztigTorsor` (`\{gU \in G / U \mid g^{-1}\delta(g) \in
   B w B\}`), surjective fibration `deligneLusztigTorsorProj` onto `T.deligneLusztigSet`, and
   commuting left `G^\delta`-action and right `\delta`-fixed torus action.
3. **Steinberg virtual character, unipotent characters, and Lusztig central Jordan twisting
   (`TauCeti.TitsSystem`)**:
   the Steinberg virtual class function `steinbergVirtualClassFunction` (`R_T^G(1) - \mathbf{1}_G`),
   exact orthogonality `\langle \mathrm{St}, \mathbf{1}_G \rangle_G = 0`, universal norm formula
   `\langle \mathrm{St}, \mathrm{St} \rangle_G = |W| - 1`, rank-one Steinberg irreducibility in
   `TauCeti.irreducibleCharacters`, principal-series unipotent characters
   `IsPrincipalUnipotentChar`, Lusztig central-character Jordan bijection
   `twistClassFunctionLinearEquiv` (preserving `characterPairing` and `irreducibleCharacters`), and
   concrete `\mathrm{GL}_2(\mathbb{F}_3)` separation between unipotent characters (degrees `1, 3`)
   and regular semisimple series (degree `4`).
4. **Grothendieck–Lusztig group resolution `\widetilde{G}` and character-sheaf IC Frobenius
   automorphisms (`TauCeti.TitsSystem`, `CategoryTheory.Triangulated.Recollement`)**:
   incidence variety `lusztigGroupResolution` (`\{(g, xB) \in G \times (G/B) \mid x^{-1} g x \in
   B\}`), conjugation equivariance `lusztigGroupConjEquiv`, fiber equivalence with group-theoretic
   Springer fibers, and functorial character-sheaf IC Frobenius extensions
   `characterSheafFrobeniusAut` commuting with perverse Weyl actions.

## Main declarations

* `TauCeti.DynkinType.ChevalleyDatum.lieTypeFixedSubgroup`,
  `TauCeti.DynkinType.ChevalleyDatum.chevalleyLangMap`,
  `TauCeti.DynkinType.ChevalleyDatum.rationalToLieTypeFixed`
* `TauCeti.KottwitzSet.langWeylKottwitzClass`,
  `TauCeti.KottwitzSet.langWeylKottwitzClass_mul_left_fixed`,
  `TauCeti.KottwitzSet.langWeylKottwitzClass_mul_right_normalizer`
* `TauCeti.TitsSystem.deligneLusztigTorsor`,
  `TauCeti.TitsSystem.deligneLusztigTorsorProj`,
  `TauCeti.TitsSystem.IsSplit.steinbergVirtualClassFunction`,
  `TauCeti.TitsSystem.IsSplit.characterPairing_steinbergVirtual_self`,
  `TauCeti.TitsSystem.IsSplit.steinbergVirtual_mem_irreducibleCharacters_of_card_weyl_two`,
  `TauCeti.TitsSystem.HasUnipotentComplement.IsPrincipalUnipotentChar`,
  `TauCeti.TitsSystem.twistClassFunctionLinearEquiv`,
  `TauCeti.TitsSystem.gl2_zmod3_unipotent_and_semisimple_lusztig_series`
* `TauCeti.TitsSystem.lusztigGroupResolution`,
  `TauCeti.TitsSystem.lusztigGroupConjEquiv`,
  `CategoryTheory.Triangulated.Recollement.characterSheafFrobeniusAut`,
  `CategoryTheory.Triangulated.Recollement.characterSheafFrobeniusAut_comm_weyl`
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Finite Groups of Lie Type `G^F`, Lang Map, and Rational Maximal Torus Classes -/

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)

/-- The **Chevalley group of Frobenius-fixed points** `G^F = (D.\mathrm{points}\,A)^{F_{p^n}}` over
a commutative ring `A` of exponential characteristic `p`. -/
noncomputable def lieTypeFixedSubgroup (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    Subgroup (D.points A) :=
  TauCeti.fixedSubgroup (D.frobenius p n A)

theorem lieTypeFixedSubgroup_def (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    D.lieTypeFixedSubgroup p n A = TauCeti.fixedSubgroup (D.frobenius p n A) := rfl

@[simp, grind =]
theorem mem_lieTypeFixedSubgroup_iff (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g : D.points A) :
    g ∈ D.lieTypeFixedSubgroup p n A ↔ D.frobenius p n A g = g := Iff.rfl

/-- At exponent `n = 0`, `D.lieTypeFixedSubgroup p 0 A` is the entire point group `⊤`. -/
@[simp]
theorem lieTypeFixedSubgroup_zero (p : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    D.lieTypeFixedSubgroup p 0 A = ⊤ :=
  TauCeti.fixedSubgroup_eq_top_iff.mpr (D.frobenius_zero p A)

/-- Tower inclusion `G^{F_{p^n}} \le G^{F_{p^{n m}}}` along iterates of Frobenius. -/
theorem lieTypeFixedSubgroup_le_mul (p n m : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    D.lieTypeFixedSubgroup p n A ≤ D.lieTypeFixedSubgroup p (n * m) A := by
  rw [lieTypeFixedSubgroup_def, lieTypeFixedSubgroup_def, ← D.frobenius_pow p n A m]
  exact TauCeti.fixedSubgroup_le_fixedSubgroup_pow (D.frobenius p n A) m

/-- The **Chevalley Lang map** `L_F : G(A) \to G(A)` sending `g \mapsto g^{-1} F_{p^n}(g)`. -/
noncomputable def chevalleyLangMap (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g : D.points A) : D.points A :=
  g⁻¹ * D.frobenius p n A g

@[simp, grind =]
theorem chevalleyLangMap_one (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    D.chevalleyLangMap p n A 1 = 1 := by
  simp [chevalleyLangMap]

/-- `L_F(g) = 1` if and only if `g \in G^F`. -/
theorem chevalleyLangMap_eq_one_iff (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g : D.points A) :
    D.chevalleyLangMap p n A g = 1 ↔ g ∈ D.lieTypeFixedSubgroup p n A := by
  rw [chevalleyLangMap, inv_mul_eq_one, eq_comm, mem_lieTypeFixedSubgroup_iff]

/-- Two points `g_1, g_2 \in G(A)` have equal Lang image `L_F(g_1) = L_F(g_2)` if and only if
`g_1 g_2^{-1} \in G^F` (i.e. `g_1 \in G^F \cdot g_2`). -/
theorem chevalleyLangMap_eq_iff (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g₁ g₂ : D.points A) :
    D.chevalleyLangMap p n A g₁ = D.chevalleyLangMap p n A g₂ ↔
      g₁ * g₂⁻¹ ∈ D.lieTypeFixedSubgroup p n A := by
  rw [chevalleyLangMap, chevalleyLangMap, mem_lieTypeFixedSubgroup_iff, map_mul, map_inv]
  constructor
  · intro h
    calc
      D.frobenius p n A g₁ * (D.frobenius p n A g₂)⁻¹
        = g₁ * (g₁⁻¹ * D.frobenius p n A g₁) * (D.frobenius p n A g₂)⁻¹ := by group
      _ = g₁ * (g₂⁻¹ * D.frobenius p n A g₂) * (D.frobenius p n A g₂)⁻¹ := by rw [h]
      _ = g₁ * g₂⁻¹ := by group
  · intro h
    calc
      g₁⁻¹ * D.frobenius p n A g₁
        = g₁⁻¹ * (D.frobenius p n A g₁ * (D.frobenius p n A g₂)⁻¹) *
            D.frobenius p n A g₂ := by group
      _ = g₁⁻¹ * (g₁ * g₂⁻¹) * D.frobenius p n A g₂ := by rw [h]
      _ = g₂⁻¹ * D.frobenius p n A g₂ := by group

/-- Canonical group homomorphism `G(k_0) \to^* G(A)^{F_{p^n}}` induced by any ring homomorphism
`\iota : k_0 \to+* A` whose image is pointwise fixed by `iterateFrobenius A p n` (such as
`\mathbb{F}_{p^n} \hookrightarrow \overline{\mathbb{F}}_p`). -/
noncomputable def rationalToLieTypeFixed {k₀ : Type*} [CommRing k₀]
    (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (ι : k₀ →+* A) (hfix : ∀ x : k₀, iterateFrobenius A p n (ι x) = ι x) :
    D.points k₀ →* D.lieTypeFixedSubgroup p n A :=
  MonoidHom.codRestrict
    ((D.pointsPresentation k₀).map (D.pointsPresentation A) ι)
    (D.lieTypeFixedSubgroup p n A)
    fun g ↦ by
      rw [mem_lieTypeFixedSubgroup_iff, frobenius_def]
      have hcomp :
          ((D.pointsPresentation A).map (D.pointsPresentation A) (iterateFrobenius A p n)).comp
            ((D.pointsPresentation k₀).map (D.pointsPresentation A) ι) =
          (D.pointsPresentation k₀).map (D.pointsPresentation A) ι := by
        rw [← TauCeti.GeneralLinear.IntegralPointsPresentation.map_comp
            (Q := D.pointsPresentation A),
          show (iterateFrobenius A p n).comp ι = ι from RingHom.ext hfix]
      exact DFunLike.congr_fun hcomp g

/-- Injectivity of `rationalToLieTypeFixed` whenever `\iota : k_0 \to+* A` is injective (in
particular when `k_0` is a field). -/
theorem rationalToLieTypeFixed_injective {k₀ : Type*} [CommRing k₀]
    (p n : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (ι : k₀ →+* A) (hfix : ∀ x : k₀, iterateFrobenius A p n (ι x) = ι x)
    (hι : Function.Injective ι) :
    Function.Injective (D.rationalToLieTypeFixed p n A ι hfix) := by
  intro x y hxy
  have hval : ((D.pointsPresentation k₀).map (D.pointsPresentation A) ι x :
      Matrix.GeneralLinearGroup (Fin D.dim) A) =
      ((D.pointsPresentation k₀).map (D.pointsPresentation A) ι y :
        Matrix.GeneralLinearGroup (Fin D.dim) A) :=
    congrArg (fun z : D.lieTypeFixedSubgroup p n A ↦
      ((z : D.points A) : Matrix.GeneralLinearGroup (Fin D.dim) A)) hxy
  rw [TauCeti.GeneralLinear.IntegralPointsPresentation.coe_map,
    TauCeti.GeneralLinear.IntegralPointsPresentation.coe_map] at hval
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have hij := congrArg (fun M : Matrix.GeneralLinearGroup (Fin D.dim) A ↦
    (M : Matrix (Fin D.dim) (Fin D.dim) A) i j) hval
  simp only [Matrix.GeneralLinearGroup.map_apply] at hij
  exact hι hij

end TauCeti.DynkinType.ChevalleyDatum

namespace TauCeti.KottwitzSet

section LangSteinbergRationalTori

variable {G W : Type*} [Group G] [Group W]

/-- **Lang–Steinberg Weyl Kottwitz Class of an `F`-Stable Torus Conjugate**: given an endomorphism
`F : G \to^* G`, an `F`-stable normalizer subgroup `N \le G` (`F(N) \subseteq N`), and a Weyl
quotient homomorphism `\pi : N \to^* W` intertwining `F|_N` with `\sigma_W : W \to^* W`, any element
`g \in G` with `g^{-1} F(g) \in N` defines a twisted conjugacy class
`[\pi(g^{-1} F(g))] \in \mathrm{KottwitzSet}\,W\,\sigma_W = H^1(F, W)`. -/
def langWeylKottwitzClass (F : G →* G) (N : Subgroup G) (σW : W →* W) (π : N →* W)
    (g : G) (hg : g⁻¹ * F g ∈ N) : KottwitzSet W σW :=
  mk (π ⟨g⁻¹ * F g, hg⟩)

/-- Left multiplication `g \mapsto x g` by an `F`-fixed point `x \in G^F` (`G^F`-conjugating the
`F`-stable torus `g T_0 g^{-1}`) preserves `langWeylKottwitzClass`. -/
theorem langWeylKottwitzClass_mul_left_fixed (F : G →* G) (N : Subgroup G) (σW : W →* W)
    (π : N →* W) {x : G} (hx : x ∈ TauCeti.fixedSubgroup F) (g : G) (hg : g⁻¹ * F g ∈ N) :
    langWeylKottwitzClass F N σW π (x * g)
        (by
          have hFx : F x = x := hx
          have hrew : (x * g)⁻¹ * F (x * g) = g⁻¹ * F g := by
            rw [map_mul, hFx]; group
          rwa [hrew]) =
      langWeylKottwitzClass F N σW π g hg := by
  have hFx : F x = x := hx
  have hrew : (x * g)⁻¹ * F (x * g) = g⁻¹ * F g := by
    rw [map_mul, hFx]; group
  simp only [langWeylKottwitzClass]
  congr 1
  exact congrArg π (Subtype.ext hrew)

/-- Right multiplication `g \mapsto g n^{-1}` by `n \in N` (which leaves the conjugate torus
`g T_0 g^{-1}` unchanged) acts on `\pi(g^{-1} F(g))` by `\sigma_W`-conjugation and therefore
preserves `langWeylKottwitzClass`. -/
theorem langWeylKottwitzClass_mul_right_normalizer (F : G →* G) (N : Subgroup G)
    (hFN : ∀ n : N, F n.1 ∈ N) (σW : W →* W) (π : N →* W)
    (hπ : ∀ n : N, π ⟨F n.1, hFN n⟩ = σW (π n))
    (g : G) (hg : g⁻¹ * F g ∈ N) (n : N) :
    langWeylKottwitzClass F N σW π (g * (n : G)⁻¹)
        (by
          have hrew : (g * (n : G)⁻¹)⁻¹ * F (g * (n : G)⁻¹) =
              (n : G) * (g⁻¹ * F g) * (F n.1)⁻¹ := by
            rw [map_mul, map_inv]; group
          rw [hrew]
          exact mul_mem (mul_mem n.2 hg) (inv_mem (hFN n))) =
      langWeylKottwitzClass F N σW π g hg := by
  have hrew : (g * (n : G)⁻¹)⁻¹ * F (g * (n : G)⁻¹) =
      (n : G) * (g⁻¹ * F g) * (F n.1)⁻¹ := by
    rw [map_mul, map_inv]; group
  have hmemN : (g * (n : G)⁻¹)⁻¹ * F (g * (n : G)⁻¹) ∈ N := by
    rw [hrew]
    exact mul_mem (mul_mem n.2 hg) (inv_mem (hFN n))
  change mk (π ⟨(g * (n : G)⁻¹)⁻¹ * F (g * (n : G)⁻¹), hmemN⟩) = mk (π ⟨g⁻¹ * F g, hg⟩)
  symm
  apply mk_eq_mk_iff.mpr
  refine ⟨π n, ?_⟩
  have hsub : (⟨(g * (n : G)⁻¹)⁻¹ * F (g * (n : G)⁻¹), hmemN⟩ : N) =
      n * ⟨g⁻¹ * F g, hg⟩ * (⟨F n.1, hFN n⟩ : N)⁻¹ := Subtype.ext hrew
  rw [hsub, map_mul, map_mul, map_inv, hπ n, sigmaConj_def]

end LangSteinbergRationalTori

end TauCeti.KottwitzSet

/-! ### 2. Deligne–Lusztig Torsors, Steinberg & Unipotent Characters, and Lusztig Twisting -/

namespace TauCeti.TitsSystem

section DeligneLusztigTorsor

variable {G : Type u} [Group G] (T : TitsSystem G) (δ : G ≃* G)
  (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)

/-- **Deligne–Lusztig Lang Torsor `\widetilde{X}(w)`**: for a unipotent subgroup `U \le B`, the
subset `\{gU \in G / U \mid g^{-1} \delta(g) \in B w B\} \subseteq G / U` covering
`T.deligneLusztigSet δ hB w \subseteq G / B`. -/
def deligneLusztigTorsor (U : Subgroup G) (hUB : U ≤ T.subgroupB) (w : T.WeylGroup) :
    Set (G ⧸ U) :=
  Subgroup.quotientMapOfLE hUB ⁻¹' PaperLib.TitsSystem.deligneLusztigSet T δ hB w

@[simp, grind =]
theorem mk_mem_deligneLusztigTorsor_iff (U : Subgroup G) (hUB : U ≤ T.subgroupB)
    (w : T.WeylGroup) (g : G) :
    (g : G ⧸ U) ∈ T.deligneLusztigTorsor δ hB U hUB w ↔ g⁻¹ * δ g ∈ T.bruhatCell w := by
  change (g : G ⧸ T.subgroupB) ∈ PaperLib.TitsSystem.deligneLusztigSet T δ hB w ↔ _
  rw [PaperLib.TitsSystem.deligneLusztigSet_def T,
    PaperLib.TitsSystem.mk_mem_lusztigSet_iff T, mul_one]

/-- Canonical torsor projection `\pi_w : \widetilde{X}(w) \to X(w)` onto the Deligne–Lusztig
chamber locus `T.deligneLusztigSet δ hB w`. -/
def deligneLusztigTorsorProj (U : Subgroup G) (hUB : U ≤ T.subgroupB) (w : T.WeylGroup)
    (x : T.deligneLusztigTorsor δ hB U hUB w) :
    PaperLib.TitsSystem.deligneLusztigSet T δ hB w :=
  ⟨Subgroup.quotientMapOfLE hUB x.1, x.2⟩

/-- Surjectivity of `\pi_w : \widetilde{X}(w) \twoheadrightarrow X(w)`. -/
theorem deligneLusztigTorsorProj_surjective (U : Subgroup G) (hUB : U ≤ T.subgroupB)
    (w : T.WeylGroup) :
    Function.Surjective (T.deligneLusztigTorsorProj δ hB U hUB w) := by
  rintro ⟨c, hc⟩
  refine Quotient.inductionOn' c (fun g hg ↦ ?_) hc
  exact ⟨⟨(g : G ⧸ U), hg⟩, rfl⟩

/-- Left translation by any `\delta`-fixed point `g_0 \in G^\delta` preserves
`\widetilde{X}(w)`. -/
theorem smul_mem_deligneLusztigTorsor_of_fixed (U : Subgroup G) (hUB : U ≤ T.subgroupB)
    (w : T.WeylGroup) {g₀ : G} (hg₀ : g₀ ∈ TauCeti.fixedSubgroup δ.toMonoidHom)
    {x : G ⧸ U} (hx : x ∈ T.deligneLusztigTorsor δ hB U hUB w) :
    g₀ • x ∈ T.deligneLusztigTorsor δ hB U hUB w := by
  refine Quotient.inductionOn' x (fun g hg ↦ ?_) hx
  change ((g₀ * g : G) : G ⧸ U) ∈ T.deligneLusztigTorsor δ hB U hUB w
  rw [mk_mem_deligneLusztigTorsor_iff] at hg ⊢
  have hfix : δ g₀ = g₀ := hg₀
  have hrew : (g₀ * g)⁻¹ * δ (g₀ * g) = g⁻¹ * δ g := by
    rw [map_mul, hfix]; group
  rwa [hrew]

/-- For a Borel unipotent complement `hU : PaperLib.TitsSystem.HasUnipotentComplement T U` and
`\delta`-fixed torus point `t \in T^\delta`, right torus translation `hU.torusRightTrans t`
preserves `\widetilde{X}(w)` and fixes every base point in `X(w)`. -/
theorem torusRightTrans_mem_deligneLusztigTorsor_of_fixed {U : Subgroup G}
    (hU : PaperLib.TitsSystem.HasUnipotentComplement T U) (w : T.WeylGroup)
    (t : PaperLib.TitsSystem.torusSubgroup T) (ht : δ (t : G) = (t : G))
    {x : G ⧸ U} (hx : x ∈ T.deligneLusztigTorsor δ hB U hU.le_subgroupB w) :
    hU.torusRightTrans t x ∈ T.deligneLusztigTorsor δ hB U hU.le_subgroupB w := by
  refine Quotient.inductionOn' x (fun g hg ↦ ?_) hx
  rw [hU.torusRightTrans_mk, mk_mem_deligneLusztigTorsor_iff]
  rw [mk_mem_deligneLusztigTorsor_iff] at hg
  have htB : (t : G) ∈ T.subgroupB := (PaperLib.TitsSystem.mem_torusSubgroup_iff.mp t.2).1
  have hrew : (g * (t : G))⁻¹ * δ (g * (t : G)) = (t : G)⁻¹ * (g⁻¹ * δ g) * (t : G) := by
    rw [map_mul, ht]; group
  rw [hrew]
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [T.bruhatCell_mk] at hg ⊢
  simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe] at hg ⊢
  obtain ⟨b₁, hb₁, b₂, hb₂, hEq⟩ := hg
  exact ⟨(t : G)⁻¹ * b₁, mul_mem (inv_mem htB) hb₁, b₂ * (t : G), mul_mem hb₂ htB,
    by rw [hEq]; group⟩

end DeligneLusztigTorsor

section SteinbergUnipotentAndJordan

/-- The trivial class function `\mathbf{1}_G \in \mathrm{ClassFunction}\,k\,G` taking constant value
`1`. -/
def trivialClassFunction (k : Type u) (G : Type v) [CommRing k] [Group G] :
    TauCeti.ClassFunction k G :=
  ⟨1, TauCeti.ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem trivialClassFunction_apply {k : Type u} {G : Type v} [CommRing k] [Group G] (g : G) :
    (trivialClassFunction k G).1 g = 1 := rfl

/-- Over a field `k` in which `|G|` is invertible, `trivialClassFunction k G` has unit norm
`\langle \mathbf{1}_G, \mathbf{1}_G \rangle_G = 1`. -/
theorem characterPairing_trivialClassFunction_self {k : Type u} {G : Type v}
    [Field k] [Group G] [Fintype G] (hG : IsUnit (Nat.card G : k)) :
    TauCeti.ClassFunction.characterPairing (trivialClassFunction k G) (trivialClassFunction k G) =
      1 := by
  rw [TauCeti.ClassFunction.characterPairing_apply]
  simp only [trivialClassFunction_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact inv_mul_cancel₀ hG.ne_zero

/-- `trivialClassFunction k G` equals `ClassFunction.ofFDRep (FDRep.ofLinearCharacter 1)`. -/
theorem trivialClassFunction_eq_ofFDRep {k : Type u} {G : Type v} [Field k] [Group G] :
    trivialClassFunction k G =
      TauCeti.ClassFunction.ofFDRep (FDRep.ofLinearCharacter (1 : G →* kˣ)) := by
  ext g
  rw [trivialClassFunction_apply, TauCeti.ClassFunction.ofFDRep_apply,
    FDRep.char_ofLinearCharacter]
  simp

/-- Over any field `k`, `1 : G → k` belongs to `TauCeti.irreducibleCharacters k G`. -/
theorem one_mem_irreducibleCharacters {k : Type u} {G : Type v} [Field k] [Group G] :
    (1 : G → k) ∈ TauCeti.irreducibleCharacters k G := by
  rw [TauCeti.mem_irreducibleCharacters_iff]
  refine ⟨1, 1, Representation.isIrreducible_of_finrank_eq_one 1 (by simp), ?_⟩
  funext g
  simp [Representation.character, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin 1)),
    Matrix.trace]

namespace HasUnipotentComplement

/-- **Pairing of `R_T^G(1)` with the Trivial Character**: for any finite group `G` with Borel
unipotent complement `hU : PaperLib.TitsSystem.HasUnipotentComplement T U` over a field `k` in
which `|G|` is invertible, `\langle R_T^G(1), \mathbf{1}_G \rangle_G = 1`. -/
theorem characterPairing_deligneLusztigZero_one_trivial {k : Type u} {G : Type v}
    [Field k] [Group G] [Fintype G] {T : TitsSystem G} {U : Subgroup G}
    (hU : PaperLib.TitsSystem.HasUnipotentComplement T U) (hG : IsUnit (Nat.card G : k)) :
    TauCeti.ClassFunction.characterPairing
        (hU.deligneLusztigZeroClassFunction
          (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1)
        (trivialClassFunction k G) = 1 := by
  classical
  let _ : Fintype (G ⧸ T.subgroupB) := Fintype.ofFinite (G ⧸ T.subgroupB)
  let _ : Fintype T.subgroupB := Fintype.ofFinite T.subgroupB
  have hf1 : (fun b : T.subgroupB ↦
      ((hU.inflateLinearChar (1 : PaperLib.TitsSystem.torusSubgroup T →* kˣ) b : kˣ) : k)) =
      fun _ ↦ (1 : k) :=
    funext fun _ ↦ by simp
  rw [TauCeti.ClassFunction.characterPairing_apply]
  simp only [PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZeroClassFunction_apply,
    trivialClassFunction_apply, mul_one, hU.deligneLusztigZero_eq_indClassFun _ 1, hf1]
  have hind (g : G) :
      Subgroup.indClassFun T.subgroupB (fun _ : T.subgroupB ↦ (1 : k)) g =
        ∑ q : G ⧸ T.subgroupB, if q.out⁻¹ * g * q.out ∈ T.subgroupB then (1 : k) else 0 := by
    rw [Subgroup.indClassFun_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.out⁻¹ * g * q.out ∈ T.subgroupB
    · rw [dite_eq_left hq, ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
    · rw [dite_eq_right hq, ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
  simp_rw [hind]
  rw [Finset.sum_comm]
  have hfiber (q : G ⧸ T.subgroupB) :
      (∑ g : G, if q.out⁻¹ * g * q.out ∈ T.subgroupB then (1 : k) else 0) =
        (Nat.card T.subgroupB : k) := by
    let e : G ≃ G := Equiv.mulLeft q.out |>.trans (Equiv.mulRight q.out⁻¹)
    rw [← e.sum_comp]
    have hmem (b : G) : q.out⁻¹ * e b * q.out ∈ T.subgroupB ↔ b ∈ T.subgroupB := by
      simp [e, mul_assoc]
    simp_rw [hmem]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card (α := G ⧸ T.subgroupB)]
  have hlag : (Nat.card (G ⧸ T.subgroupB) : k) * (Nat.card T.subgroupB : k) =
      (Nat.card G : k) := by
    rw [← Nat.cast_mul, ← Subgroup.index_eq_card, Subgroup.index_mul_card]
  rw [hlag, inv_mul_cancel₀ hG.ne_zero]

/-- **Principal-Series Unipotent Irreducible Character Predicate**: an irreducible character
`\chi \in \mathrm{irreducibleCharacters}\,k\,G` is a **principal-series unipotent character** if it
appears with nonzero multiplicity in `R_T^G(1)`. -/
def IsPrincipalUnipotentChar {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    {T : TitsSystem G} {U : Subgroup G} (hU : PaperLib.TitsSystem.HasUnipotentComplement T U)
    (hG : IsUnit (Nat.card G : k)) (χ : G → k) : Prop :=
  χ ∈ TauCeti.irreducibleCharacters k G ∧
    ∃ hχ : χ ∈ TauCeti.ClassFunction k G,
      TauCeti.ClassFunction.characterPairing ⟨χ, hχ⟩
        (hU.deligneLusztigZeroClassFunction
          (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1) ≠ 0

/-- The trivial character `1 : G → k` is always a principal-series unipotent character. -/
theorem isPrincipalUnipotentChar_one {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    {T : TitsSystem G} {U : Subgroup G} (hU : PaperLib.TitsSystem.HasUnipotentComplement T U)
    (hG : IsUnit (Nat.card G : k)) :
    IsPrincipalUnipotentChar hU hG (1 : G → k) := by
  refine ⟨one_mem_irreducibleCharacters, (trivialClassFunction k G).2, ?_⟩
  rw [TauCeti.ClassFunction.characterPairing_symm,
    show (⟨1, (trivialClassFunction k G).2⟩ : TauCeti.ClassFunction k G) = trivialClassFunction k G
      from rfl,
    characterPairing_deligneLusztigZero_one_trivial hU hG]
  exact one_ne_zero

end HasUnipotentComplement

namespace IsSplit

variable {k G : Type u} [Field k] [Group G] [Fintype G] {T : TitsSystem G} {p : ℕ} {U : Subgroup G}

/-- The **Steinberg virtual class function** `\mathrm{St}_G = R_T^G(1) - \mathbf{1}_G` of a finite
split `(B, N)`-pair. -/
noncomputable def steinbergVirtualClassFunction (hS : PaperLib.TitsSystem.IsSplit T p U)
    (hG : IsUnit (Nat.card G : k)) : TauCeti.ClassFunction k G :=
  hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
      (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1 -
    trivialClassFunction k G

/-- Degree of `steinbergVirtualClassFunction` at `1 \in G` equals `[G : B] - 1`. -/
theorem steinbergVirtualClassFunction_one (hS : PaperLib.TitsSystem.IsSplit T p U)
    (hG : IsUnit (Nat.card G : k)) :
    (steinbergVirtualClassFunction hS hG).1 1 = (T.subgroupB.index : k) - 1 := by
  rw [steinbergVirtualClassFunction, Submodule.coe_sub, Pi.sub_apply,
    hS.hasUnipotentComplement.deligneLusztigZeroClassFunction_eq_ofFDRep,
    TauCeti.ClassFunction.ofFDRep_apply, FDRep.char_one,
    hS.hasUnipotentComplement.finrank_principalSeriesFDRep]
  rfl

/-- `steinbergVirtualClassFunction` belongs to the virtual-character lattice
`TauCeti.virtualCharacters k G`. -/
theorem steinbergVirtualClassFunction_mem_virtualCharacters
    (hS : PaperLib.TitsSystem.IsSplit T p U) (hG : IsUnit (Nat.card G : k)) :
    ((steinbergVirtualClassFunction hS hG : TauCeti.ClassFunction k G) : G → k) ∈
      TauCeti.virtualCharacters k G := by
  have hcoe (V : FDRep k G) :
      ((TauCeti.ClassFunction.ofFDRep V : TauCeti.ClassFunction k G) : G → k) = V.character :=
    funext fun g ↦ TauCeti.ClassFunction.ofFDRep_apply V g
  rw [steinbergVirtualClassFunction, Submodule.coe_sub,
    hS.hasUnipotentComplement.deligneLusztigZeroClassFunction_eq_ofFDRep,
    trivialClassFunction_eq_ofFDRep, hcoe, hcoe]
  exact sub_mem (TauCeti.character_mem_virtualCharacters _)
    (TauCeti.character_mem_virtualCharacters _)

/-- **Orthogonality of the Steinberg Virtual Character to `\mathbf{1}_G`**:
`\langle \mathrm{St}_G, \mathbf{1}_G \rangle_G = 0`. -/
theorem characterPairing_steinbergVirtual_trivial (hS : PaperLib.TitsSystem.IsSplit T p U)
    (hG : IsUnit (Nat.card G : k)) :
    TauCeti.ClassFunction.characterPairing (steinbergVirtualClassFunction hS hG)
        (trivialClassFunction k G) = 0 := by
  rw [steinbergVirtualClassFunction, map_sub, LinearMap.sub_apply,
    HasUnipotentComplement.characterPairing_deligneLusztigZero_one_trivial
      hS.hasUnipotentComplement hG,
    characterPairing_trivialClassFunction_self hG, sub_self]

/-- **Universal Norm Formula for `R_T^G(1) - \mathbf{1}_G`**: for any finite split `(B, N)`-pair,
`\langle \mathrm{St}_G, \mathrm{St}_G \rangle_G = |W| - 1`. -/
theorem characterPairing_steinbergVirtual_self (hS : PaperLib.TitsSystem.IsSplit T p U)
    (hG : IsUnit (Nat.card G : k)) :
    TauCeti.ClassFunction.characterPairing (steinbergVirtualClassFunction hS hG)
        (steinbergVirtualClassFunction hS hG) = (Nat.card T.WeylGroup : k) - 1 := by
  have hstab :
      Nat.card {w : T.WeylGroup // w • (1 : PaperLib.TitsSystem.torusSubgroup T →* kˣ) = 1} =
        Nat.card T.WeylGroup :=
    Nat.card_congr
      { toFun := Subtype.val
        invFun := fun w ↦ ⟨w, PaperLib.TitsSystem.weylCharacterSMul_one w⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hRR : TauCeti.ClassFunction.characterPairing
      (hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
        (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1)
      (hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
        (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1) =
      (Nat.card T.WeylGroup : k) := by
    rw [hS.characterPairing_deligneLusztigZero hG 1 1, hstab]
  have hR1 := HasUnipotentComplement.characterPairing_deligneLusztigZero_one_trivial
    hS.hasUnipotentComplement hG
  have h1R : TauCeti.ClassFunction.characterPairing (trivialClassFunction k G)
      (hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
        (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1) = 1 := by
    rw [TauCeti.ClassFunction.characterPairing_symm, hR1]
  have h11 := characterPairing_trivialClassFunction_self hG
  rw [steinbergVirtualClassFunction]
  simp only [map_sub, LinearMap.sub_apply, hRR, hR1, h1R, h11]
  ring

/-- **Rank-One Steinberg Irreducibility Theorem**: in any finite group `G` with a split
`(B, N)`-pair whose Weyl group has order `|W| = 2`, `steinbergVirtualClassFunction` is a genuine
unipotent irreducible character in `TauCeti.irreducibleCharacters k G` of degree `[G : B] - 1`. -/
theorem steinbergVirtual_mem_irreducibleCharacters_of_card_weyl_two [IsAlgClosed k] [CharZero k]
    (hS : PaperLib.TitsSystem.IsSplit T p U) (hG : IsUnit (Nat.card G : k))
    (hW : Nat.card T.WeylGroup = 2) :
    ((steinbergVirtualClassFunction hS hG : TauCeti.ClassFunction k G) : G → k) ∈
        TauCeti.irreducibleCharacters k G ∧
      HasUnipotentComplement.IsPrincipalUnipotentChar hS.hasUnipotentComplement hG
        ((steinbergVirtualClassFunction hS hG : TauCeti.ClassFunction k G) : G → k) := by
  have hnorm : TauCeti.ClassFunction.characterPairing (steinbergVirtualClassFunction hS hG)
      (steinbergVirtualClassFunction hS hG) = 1 := by
    rw [characterPairing_steinbergVirtual_self hS hG, hW]
    norm_num
  have hidx : 1 ≤ T.subgroupB.index := Nat.one_le_iff_ne_zero.mpr T.subgroupB.index_ne_zero
  have hdeg : ((steinbergVirtualClassFunction hS hG : TauCeti.ClassFunction k G) : G → k) 1 =
      ((T.subgroupB.index - 1 : ℕ) : k) := by
    rw [steinbergVirtualClassFunction_one hS hG, Nat.cast_sub hidx, Nat.cast_one]
  have hirr := TauCeti.mem_irreducibleCharacters_of_characterPairing_self_eq_one
    (steinbergVirtualClassFunction_mem_virtualCharacters hS hG) hnorm hdeg
  refine ⟨hirr, hirr, (steinbergVirtualClassFunction hS hG).2, ?_⟩
  have hpair : TauCeti.ClassFunction.characterPairing (steinbergVirtualClassFunction hS hG)
      (hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
        (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1) = 1 := by
    have h0 := characterPairing_steinbergVirtual_trivial hS hG
    have hdiff : hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
        (isUnit_natCard_subgroup (PaperLib.TitsSystem.torusSubgroup T) hG) 1 =
        steinbergVirtualClassFunction hS hG + trivialClassFunction k G := by
      simp [steinbergVirtualClassFunction]
    rw [hdiff, map_add, hnorm, h0, add_zero]
  rw [show (⟨_, (steinbergVirtualClassFunction hS hG).2⟩ : TauCeti.ClassFunction k G) =
      steinbergVirtualClassFunction hS hG from rfl, hpair]
  exact one_ne_zero

end IsSplit

/-- **Lusztig Central-Character Twisting Equivalence**: multiplying class functions pointwise by a
linear character `\omega : G \to^* k^\times` defines a `k`-linear automorphism of
`TauCeti.ClassFunction k G` (modeling Jordan central twisting `\mathcal{E}(G^F, zs) \simeq
\mathcal{E}(G^F, s)`). -/
def twistClassFunctionLinearEquiv {k : Type u} {G : Type v} [CommRing k] [Group G]
    (ω : G →* kˣ) : TauCeti.ClassFunction k G ≃ₗ[k] TauCeti.ClassFunction k G where
  toFun f := ⟨fun g ↦ (ω g : k) * f.1 g, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by
    have hω : ω (h * g * h⁻¹) = ω g := by
      rw [map_mul, map_mul, map_inv, mul_comm (ω h), mul_assoc, mul_inv_cancel, mul_one]
    rw [hω, (TauCeti.ClassFunction.mem_iff.mp f.2) g h]⟩
  map_add' f₁ f₂ := by ext g; simp [mul_add]
  map_smul' c f := by ext g; simp [mul_left_comm]
  invFun f := ⟨fun g ↦ ((ω g)⁻¹ : kˣ) * f.1 g, TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by
    have hω : ω (h * g * h⁻¹) = ω g := by
      rw [map_mul, map_mul, map_inv, mul_comm (ω h), mul_assoc, mul_inv_cancel, mul_one]
    rw [hω, (TauCeti.ClassFunction.mem_iff.mp f.2) g h]⟩
  left_inv f := by
    ext g
    change ((ω g)⁻¹ : kˣ) * ((ω g : k) * f.1 g) = f.1 g
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv f := by
    ext g
    change (ω g : k) * (((ω g)⁻¹ : kˣ) * f.1 g) = f.1 g
    rw [← mul_assoc, Units.mul_inv, one_mul]

@[simp, grind =]
theorem twistClassFunctionLinearEquiv_apply {k : Type u} {G : Type v} [CommRing k] [Group G]
    (ω : G →* kˣ) (f : TauCeti.ClassFunction k G) (g : G) :
    (twistClassFunctionLinearEquiv ω f).1 g = (ω g : k) * f.1 g := rfl

/-- `twistClassFunctionLinearEquiv ω` is an **isometry** of `ClassFunction.characterPairing` and
preserves character degrees at `1 \in G`. -/
theorem characterPairing_twistClassFunctionLinearEquiv {k : Type u} {G : Type v}
    [Field k] [Group G] [Fintype G] (ω : G →* kˣ) (f₁ f₂ : TauCeti.ClassFunction k G) :
    TauCeti.ClassFunction.characterPairing (twistClassFunctionLinearEquiv ω f₁)
        (twistClassFunctionLinearEquiv ω f₂) =
      TauCeti.ClassFunction.characterPairing f₁ f₂ ∧
      (twistClassFunctionLinearEquiv ω f₁).1 1 = f₁.1 1 := by
  refine ⟨?_, by simp⟩
  rw [TauCeti.ClassFunction.characterPairing_apply, TauCeti.ClassFunction.characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [twistClassFunctionLinearEquiv_apply, map_inv]
  calc
    (ω g : k) * f₁.1 g * (((ω g)⁻¹ : kˣ) * f₂.1 g⁻¹)
      = ((ω g : k) * ((ω g)⁻¹ : kˣ)) * (f₁.1 g * f₂.1 g⁻¹) := by ring
    _ = f₁.1 g * f₂.1 g⁻¹ := by rw [Units.mul_inv, one_mul]

/-- Twisting by `\omega : G \to^* k^\times` preserves `TauCeti.irreducibleCharacters k G`
bijectively (`\chi \in \mathrm{Irr}(G) \iff \omega \cdot \chi \in \mathrm{Irr}(G)`). -/
theorem twist_mem_irreducibleCharacters_iff {k : Type u} {G : Type v} [Field k] [Group G]
    (ω : G →* kˣ) (χ : G → k) :
    (fun g ↦ (ω g : k) * χ g) ∈ TauCeti.irreducibleCharacters k G ↔
      χ ∈ TauCeti.irreducibleCharacters k G := by
  have haux : ∀ (ψ : G →* kˣ) (f : G → k),
      f ∈ TauCeti.irreducibleCharacters k G →
        (fun g ↦ (ψ g : k) * f g) ∈ TauCeti.irreducibleCharacters k G := by
    intro ψ f hf
    rw [TauCeti.mem_irreducibleCharacters_iff] at hf ⊢
    obtain ⟨n, ρ, hρ, rfl⟩ := hf
    let ρ' : Representation k G (Fin n → k) :=
      { toFun := fun g ↦ (ψ g : k) • ρ g
        map_one' := by simp
        map_mul' := fun g h ↦
          LinearMap.ext fun v ↦ funext fun i ↦ by
            simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
              map_mul, Units.val_mul, map_smul]
            ring }
    refine ⟨n, ρ', ?_, ?_⟩
    · have : Nontrivial (Fin n → k) := hρ.nontrivial
      refine ⟨fun W ↦ ?_⟩
      let W₀ : Subrepresentation ρ :=
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun g v hv ↦ by
            have hmem := W.apply_mem_toSubmodule g hv
            change (ψ g : k) • ρ g v ∈ W.toSubmodule at hmem
            simpa [smul_smul] using W.toSubmodule.smul_mem (((ψ g)⁻¹ : kˣ) : k) hmem }
      have : ρ.IsIrreducible := hρ
      rcases eq_bot_or_eq_top W₀ with hbot | htop
      · left
        apply Subrepresentation.toSubmodule_injective
        change W₀.toSubmodule = (⊥ : Subrepresentation ρ').toSubmodule
        rw [hbot]
        rfl
      · right
        apply Subrepresentation.toSubmodule_injective
        change W₀.toSubmodule = (⊤ : Subrepresentation ρ').toSubmodule
        rw [htop]
        rfl
    · funext g
      simp [ρ', Representation.character, map_smul]
  refine ⟨fun h ↦ ?_, haux ω χ⟩
  have hinv := haux ω⁻¹ (fun g ↦ (ω g : k) * χ g) h
  have hfun : (fun g ↦ ((ω⁻¹ g : kˣ) : k) * ((ω g : k) * χ g)) = χ := funext fun g ↦ by
    rw [MonoidHom.inv_apply, ← mul_assoc, Units.inv_mul, one_mul]
  rwa [hfun] at hinv

/-- **Concrete `\mathrm{GL}_2(\mathbb{F}_3)` Unipotent vs. Regular Semisimple Lusztig Series**:
in `G = \mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})` over `\mathbb{C}`:
1. Both the trivial character `\mathbf{1}_G` (degree `1`) and the Steinberg character
   `\mathrm{St}_G` (degree `3`) are distinct principal-series unipotent irreducible characters;
2. The regular principal-series character `R_T^G(\theta_{\mathrm{reg}})` (degree `4`) is an
   irreducible character that is orthogonal to `R_T^G(1)` and hence **not** unipotent. -/
theorem gl2_zmod3_unipotent_and_semisimple_lusztig_series :
    let hS := PaperLib.isSplit_glTitsSystem_zmod3
    let hU := PaperLib.hasUnipotentComplement_glTitsSystem (ZMod 3) 1
    let hG := PaperLib.isUnit_natCard_gl2_zmod3
    let st := IsSplit.steinbergVirtualClassFunction hS hG
    let reg := hU.deligneLusztigZeroClassFunction
      (isUnit_natCard_subgroup _ hG) PaperLib.gl2ZMod3RegularTorusChar
    HasUnipotentComplement.IsPrincipalUnipotentChar hU hG
        (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) → ℂ) ∧
      HasUnipotentComplement.IsPrincipalUnipotentChar hU hG st.1 ∧
      st.1 1 = 3 ∧
      (reg.1 ∈ TauCeti.irreducibleCharacters ℂ (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ∧
      reg.1 1 = 4 ∧
      ¬ HasUnipotentComplement.IsPrincipalUnipotentChar hU hG reg.1 := by
  intro hS hU hG st reg
  have hW2 : Nat.card (TauCeti.glTitsSystem (ZMod 3) 1).WeylGroup = 2 := by
    simpa [PaperLib.stabilizer_gl2ZMod3_one_eq_top] using
      PaperLib.natCard_stabilizer_gl2ZMod3_one
  have hst := IsSplit.steinbergVirtual_mem_irreducibleCharacters_of_card_weyl_two hS hG hW2
  have hidx4 : (TauCeti.glTitsSystem (ZMod 3) 1).subgroupB.index = 4 := by
    have h4 := PaperLib.finrank_principalSeriesFDRep_gl2ZMod3RegularTorusChar
    rwa [hU.finrank_principalSeriesFDRep] at h4
  have hst_deg : st.1 1 = 3 := by
    rw [IsSplit.steinbergVirtualClassFunction_one hS hG, hidx4]
    norm_num
  have hreg_deg : reg.1 1 = 4 := by
    rw [show reg = TauCeti.ClassFunction.ofFDRep
        (hU.principalSeriesFDRep PaperLib.gl2ZMod3RegularTorusChar) from
      hU.deligneLusztigZeroClassFunction_eq_ofFDRep _ _,
      TauCeti.ClassFunction.ofFDRep_apply, FDRep.char_one,
      PaperLib.finrank_principalSeriesFDRep_gl2ZMod3RegularTorusChar]
    norm_num
  have hreg_irr : reg.1 ∈ TauCeti.irreducibleCharacters ℂ _ := by
    have hcoe : reg.1 =
        (hU.principalSeriesFDRep PaperLib.gl2ZMod3RegularTorusChar).character :=
      funext fun g ↦ by
        rw [show reg = TauCeti.ClassFunction.ofFDRep
            (hU.principalSeriesFDRep PaperLib.gl2ZMod3RegularTorusChar) from
          hU.deligneLusztigZeroClassFunction_eq_ofFDRep _ _,
          TauCeti.ClassFunction.ofFDRep_apply]
    have hmem : reg.1 ∈ TauCeti.virtualCharacters ℂ _ := by
      rw [hcoe]
      exact TauCeti.character_mem_virtualCharacters _
    exact TauCeti.mem_irreducibleCharacters_of_characterPairing_self_eq_one hmem
      PaperLib.characterPairing_deligneLusztigZero_gl2ZMod3RegularTorusChar
      (n := 4) (by rw [hreg_deg]; norm_num)
  have hreg_not_unip : ¬ HasUnipotentComplement.IsPrincipalUnipotentChar hU hG reg.1 := by
    rintro ⟨_, _, hne⟩
    apply hne
    rw [show (⟨reg.1, _⟩ : TauCeti.ClassFunction ℂ _) = reg from rfl]
    rw [hS.characterPairing_deligneLusztigZero hG PaperLib.gl2ZMod3RegularTorusChar 1]
    have hempty : IsEmpty {w : (TauCeti.glTitsSystem (ZMod 3) 1).WeylGroup //
        w • PaperLib.gl2ZMod3RegularTorusChar = 1} := by
      refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
      have hw1 : PaperLib.gl2ZMod3RegularTorusChar = 1 := by
        calc
          PaperLib.gl2ZMod3RegularTorusChar =
              w⁻¹ • (w • PaperLib.gl2ZMod3RegularTorusChar) :=
            (inv_smul_smul w _).symm
          _ = w⁻¹ • 1 := by rw [hw]
          _ = 1 := PaperLib.TitsSystem.weylCharacterSMul_one w⁻¹
      let d : Fin 2 → (ZMod 3)ˣ := fun i ↦ if i = 0 then -1 else 1
      have hd : TauCeti.diagGL d ∈
          PaperLib.TitsSystem.torusSubgroup (TauCeti.glTitsSystem (ZMod 3) 1) :=
        (PaperLib.glTitsSystem_torusSubgroup (ZMod 3) 1).symm ▸
          TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩
      have heval := DFunLike.congr_fun hw1 ⟨TauCeti.diagGL d, hd⟩
      rw [PaperLib.gl2ZMod3RegularTorusChar_diagGL] at heval
      simp only [d, ↓reduceIte, PaperLib.zmod3SignChar_neg_one, MonoidHom.one_apply] at heval
      exact absurd (congrArg Units.val heval) (by norm_num)
    simp
  exact ⟨HasUnipotentComplement.isPrincipalUnipotentChar_one hU hG, hst.2, hst_deg, hreg_irr,
    hreg_deg, hreg_not_unip⟩

end SteinbergUnipotentAndJordan

/-! ### 3. Grothendieck–Lusztig Group Resolution `\widetilde{G}` and Character-Sheaf IC Frobenius -/

section LusztigGroupResolution

variable {G : Type u} [Group G]

/-- **Grothendieck–Lusztig Group Incidence Variety**
`\widetilde{G} = \{(g, xB) \in G \times (G/B) \mid g \cdot xB = xB\} =
\{(g, xB) \mid x^{-1} g x \in B\}` underlying Lusztig's character sheaves. -/
def lusztigGroupResolution (B : Subgroup G) : Set (G × (G ⧸ B)) :=
  {p | p.1 • p.2 = p.2}

@[simp, grind =]
theorem mem_lusztigGroupResolution_iff {B : Subgroup G} {p : G × (G ⧸ B)} :
    p ∈ lusztigGroupResolution B ↔ p.1 • p.2 = p.2 := Iff.rfl

/-- Explicit coset-conjugation criterion: `(g, xB) \in \widetilde{G} \iff x^{-1} g x \in B`. -/
theorem mem_lusztigGroupResolution_mk_iff (B : Subgroup G) (g x : G) :
    (g, (x : G ⧸ B)) ∈ lusztigGroupResolution B ↔ x⁻¹ * g * x ∈ B := by
  change ((g * x : G) : G ⧸ B) = (x : G ⧸ B) ↔ x⁻¹ * g * x ∈ B
  rw [QuotientGroup.eq, show (g * x)⁻¹ * x = (x⁻¹ * g * x)⁻¹ by group, inv_mem_iff]

/-- Group projection `\pi_G : \widetilde{G} \to G` sending `(g, xB) \mapsto g`. -/
def lusztigGroupProj {B : Subgroup G} (p : lusztigGroupResolution B) : G := p.1.1

/-- Flag projection `\pi_{\mathcal{B}} : \widetilde{G} \to G / B` sending `(g, xB) \mapsto xB`. -/
def lusztigFlagProj {B : Subgroup G} (p : lusztigGroupResolution B) : G ⧸ B := p.1.2

/-- Adjoint `G`-conjugation bijection `(g, c) \mapsto (h g h^{-1}, h \cdot c)` on `\widetilde{G}`,
making `\pi_G : \widetilde{G} \to G` `G`-conjugation-equivariant. -/
def lusztigGroupConjEquiv (B : Subgroup G) (h : G) :
    lusztigGroupResolution B ≃ lusztigGroupResolution B where
  toFun p := ⟨(h * p.1.1 * h⁻¹, h • p.1.2), by
    change (h * p.1.1 * h⁻¹) • (h • p.1.2) = h • p.1.2
    rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one, ← smul_smul, p.2]⟩
  invFun p := ⟨(h⁻¹ * p.1.1 * h, h⁻¹ • p.1.2), by
    change (h⁻¹ * p.1.1 * h) • (h⁻¹ • p.1.2) = h⁻¹ • p.1.2
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one, ← smul_smul, p.2]⟩
  left_inv p := Subtype.ext (Prod.ext (by group) (inv_smul_smul h p.1.2))
  right_inv p := Subtype.ext (Prod.ext (by group) (smul_inv_smul h p.1.2))

@[simp, grind =]
theorem lusztigGroupConjEquiv_proj (B : Subgroup G) (h : G) (p : lusztigGroupResolution B) :
    lusztigGroupProj (lusztigGroupConjEquiv B h p) = h * lusztigGroupProj p * h⁻¹ := rfl

/-- Canonical bijection identifying the fiber `\pi_G^{-1}(g)` of `\widetilde{G} \to G` with the
fixed-flag locus `\{c \in G / B \mid g \cdot c = c\}` (the group-theoretic Springer fiber). -/
def lusztigGroupFiberEquivFixedFlags (B : Subgroup G) (g : G) :
    {p : lusztigGroupResolution B // lusztigGroupProj p = g} ≃ {c : G ⧸ B // g • c = c} where
  toFun p := ⟨p.1.1.2, Eq.ndrec (motive := fun z ↦ z • p.1.1.2 = p.1.1.2) p.1.2 p.2⟩
  invFun c := ⟨⟨(g, c.1), c.2⟩, rfl⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext p.2.symm rfl))
  right_inv _ := Subtype.ext rfl

end LusztigGroupResolution

end TauCeti.TitsSystem

namespace CategoryTheory.Triangulated.Recollement

open CategoryTheory Limits Pretriangulated Triangulated
open PaperLib.CategoryTheory.Triangulated.Recollement

section CharacterSheafWeilStructure

variable {D_Z : Type u₁} {D_X : Type u} {D_U : Type u₂}
  [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z] [HasShift D_Z ℤ]
  [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  [Category.{v} D_X] [Preadditive D_X] [HasZeroObject D_X] [HasShift D_X ℤ]
  [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X] [IsTriangulated D_X]
  [Category.{v₂} D_U] [Preadditive D_U] [HasZeroObject D_U] [HasShift D_U ℤ]
  [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]
  (R : Recollement D_Z D_X D_U) (t_Z : TStructure D_Z) (t_U : TStructure D_U)

/-- **Character-Sheaf IC Frobenius Extension**: any Weil/Frobenius automorphism `\varphi_U \in
\mathrm{Aut}(F)` on an open-stratum heart object `F \in D_U^\heartsuit` extends canonically via
intermediate extension to a Frobenius automorphism `\mathrm{IC}(\varphi_U) \in
\mathrm{Aut}(\mathrm{IC}(F))`. -/
noncomputable def characterSheafFrobeniusAut [IsTriangulated D_Z] [IsTriangulated D_U]
    {F : t_U.heart.FullSubcategory} (φ_U : Aut F) :
    Aut ((icComplex R t_Z t_U).obj F) :=
  (Functor.FullyFaithful.ofFullyFaithful (icComplex R t_Z t_U)).autMulEquivOfFullyFaithful F φ_U

@[simp, grind =]
theorem characterSheafFrobeniusAut_hom [IsTriangulated D_Z] [IsTriangulated D_U]
    {F : t_U.heart.FullSubcategory} (φ_U : Aut F) :
    (R.characterSheafFrobeniusAut t_Z t_U φ_U).asIso.hom =
      (icComplex R t_Z t_U).map φ_U.asIso.hom := rfl

/-- **Commutation of IC Frobenius and Weyl Automorphisms**: if `\varphi_U \in \mathrm{Aut}(F)`
commutes with the deck action `\rho : W \to^* \mathrm{Aut}(F)`, then `characterSheafFrobeniusAut`
commutes with every induced Weyl automorphism on `\mathrm{IC}(F)` (so the `\rho`-isotypic summands —
Lusztig's character sheaves — inherit canonical Weil structures). -/
theorem characterSheafFrobeniusAut_comm_weyl [IsTriangulated D_Z] [IsTriangulated D_U]
    {W : Type*} [Group W] {F : t_U.heart.FullSubcategory}
    (φ_U : Aut F) (ρ : W →* Aut F) (hcomm : ∀ w : W, Commute φ_U (ρ w)) (w : W) :
    Commute (R.characterSheafFrobeniusAut t_Z t_U φ_U)
      ((Functor.FullyFaithful.ofFullyFaithful (icComplex R t_Z t_U)).autMulEquivOfFullyFaithful F
        (ρ w)) :=
  (hcomm w).map
    ((Functor.FullyFaithful.ofFullyFaithful (icComplex R t_Z t_U)).autMulEquivOfFullyFaithful
      F).toMonoidHom

end CharacterSheafWeilStructure

end CategoryTheory.Triangulated.Recollement
