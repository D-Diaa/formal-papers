/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.GenuineFixedSplitting

import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finset.Sort

/-!
# Isotropy Filtration and the tom Dieck Orbit-Type Splitting

Under standard Lean axioms, this module builds on
`PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.GenuineFixedSplitting` to develop
cardinality-monotone isotropy filtrations on `OrbitType G` and establish the tom Dieck
orbit-type splitting theorem for equivariant suspension spectra:
1. Existence of cardinality-monotone linear extensions of the subconjugacy poset on `OrbitType G`
   (`exists_orbitType_linearExtension`) and the induced isotropy filtration `isotropyFiltration`
   of `Subgroup G` by subgroup families (`isotropyFiltration_isFamilyOrEmpty`).
2. The single-orbit adjacent-step distinguished triangle in `E.Cat ⊥`
   (`EquivariantFixedCategory.adjacentOrbitStep_distTriang`).
3. The tom Dieck orbit-type splitting theorem for categorical fixed points of equivariant
   suspension spectra (`EquivariantFixedCategory.categoricalFixed_tomDieck_orbitSplitting`).
4. Canonical identification of the top single-orbit slice with geometric fixed points
   (`EquivariantFixedCategory.categoricalFixedSingleOrbitSliceTopIso`,
   `EquivariantFixedCategory.categoricalFixed_singleOrbitSlice_top`).

## Main definitions

- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.isotropyFiltration`.
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.EquivariantFixedCategory`
  (`.categoricalFixedSingleOrbitSliceTopIso`).

## Main results

- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.exists_orbitType_linearExtension`,
  `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.isotropyFiltration_isFamilyOrEmpty`.
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.EquivariantFixedCategory`
  (`.adjacentOrbitStep_distTriang`, `.categoricalFixed_tomDieck_orbitSplitting`,
  `.categoricalFixed_singleOrbitSlice_top`).

## References

- T. tom Dieck, *Orbittypen und äquivariante Homologie. II*, Archiv der Mathematik 26 (1975),
  650–662, `doi:10.1007/bf01229795`.
- L. G. Lewis, J. P. May, and M. Steinberger, *Equivariant Stable Homotopy Theory*, Lecture Notes
  in Mathematics 1213, Springer, 1986, `doi:10.1007/bfb0075778`.
- S. Schwede, *Global Homotopy Theory*, New Mathematical Monographs 34, Cambridge University Press,
  2018, `doi:10.1017/9781108349161`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck

universe v u w

/-! ### 1. Cardinality-Monotone Isotropy Filtrations -/

section IsotropyFiltration
open scoped Pointwise

private lemma subgroup_map_conj_eq_smul {G : Type u} [Group G] (g : G) (K : Subgroup G) :
    Subgroup.map (MulAut.conj g).toMonoidHom K = MulAut.conj g • K := by
  ext x; rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [MulAut.smul_def, mul_assoc] using hy,
    fun hx ↦ ⟨g⁻¹ * x * g, by simpa [MulAut.smul_def] using hx, by simp [mul_assoc]⟩⟩

/-- Every finite group `G` admits a cardinality-monotone linear extension
`Fin |OrbitType G| ≃ OrbitType G` reflecting the subconjugacy partial order:
`e j ≤ e i → j ≤ i`. -/
theorem exists_orbitType_linearExtension (G : Type u) [Group G] [Finite G] :
    ∃ e : Fin (Fintype.card (OrbitType G)) ≃ OrbitType G,
      ∀ i j : Fin (Fintype.card (OrbitType G)), e j ≤ e i → j ≤ i := by
  classical
  let n := Fintype.card (OrbitType G); let idx : OrbitType G ≃ Fin n := Fintype.equivFin _
  let key : OrbitType G ↪ Lex (ℕ × Fin n) := ⟨fun o ↦ toLex (o.card, idx o),
    fun _ _ h ↦ idx.injective (Prod.ext_iff.mp (congrArg ofLex h)).2⟩
  let sImg := Finset.univ.map key
  let iso : Fin n ≃o ↥sImg := Finset.orderIsoOfFin sImg (by rw [Finset.card_map, Finset.card_univ])
  let eFun : Fin n → OrbitType G := fun i ↦ idx.symm (ofLex (iso i).1).2
  have heFun : ∀ {i : Fin n} {o : OrbitType G}, (iso i).1 = key o → eFun i = o :=
    fun ho ↦ by simp only [eFun, ho]; exact idx.symm_apply_apply _
  let e : Fin n ≃ OrbitType G :=
    ⟨eFun, fun o ↦ iso.symm ⟨key o, Finset.mem_map.mpr ⟨o, Finset.mem_univ o, rfl⟩⟩,
      fun i ↦ by obtain ⟨o, _, ho⟩ := Finset.mem_map.mp (iso i).2; simp only [heFun ho.symm]
                 apply iso.injective; ext; rw [iso.apply_symm_apply]; exact ho,
      fun o ↦ by simp only [eFun, iso.apply_symm_apply]; exact idx.symm_apply_apply o⟩
  refine ⟨e, fun i j hle ↦ ?_⟩; by_contra hlt; have hij : i < j := lt_of_not_ge hlt
  obtain ⟨oi, _, hoi⟩ := Finset.mem_map.mp (iso i).2
  obtain ⟨oj, _, hoj⟩ := Finset.mem_map.mp (iso j).2
  have hlex : key oi ≤ key oj := by rw [hoi, hoj]; exact iso.monotone hij.le
  have hcard : (e i).card ≤ (e j).card := by
    change (eFun i).card ≤ (eFun j).card; rw [heFun hoi.symm, heFun hoj.symm]
    rcases Prod.Lex.le_iff.mp hlex with h | ⟨h, _⟩ <;> exact h.le
  exact (not_le_of_gt (OrbitType.card_lt_of_lt
    (lt_of_le_of_ne hle fun h ↦ hij.ne (e.injective h).symm))) hcard

section Filtration
variable {G : Type u} [Group G]

/-- The `k`-th stage of the isotropy filtration on `Subgroup G` induced by an enumeration
`e : Fin n ≃ OrbitType G`, consisting of subgroups whose orbit type appears at an index `< k`. -/
def isotropyFiltration {n : ℕ} (e : Fin n ≃ OrbitType G) (k : ℕ) : Set (Subgroup G) :=
  {K : Subgroup G | ∃ i : Fin n, i.1 < k ∧ OrbitType.mk K = e i}

/-- Definitional unfolding of `isotropyFiltration`. -/
theorem isotropyFiltration_def {n : ℕ} (e : Fin n ≃ OrbitType G) (k : ℕ) :
    isotropyFiltration e k =
      {K : Subgroup G | ∃ i : Fin n, i.1 < k ∧ OrbitType.mk K = e i} := by
  unfold isotropyFiltration; rfl

/-- The zeroth stage `isotropyFiltration e 0` is empty. -/
@[simp]
theorem isotropyFiltration_zero {n : ℕ} (e : Fin n ≃ OrbitType G) :
    isotropyFiltration e 0 = ∅ := by
  ext K; simp [isotropyFiltration]

/-- The top stage `isotropyFiltration e n` is the full set `Set.univ` of all subgroups. -/
@[simp]
theorem isotropyFiltration_top {n : ℕ} (e : Fin n ≃ OrbitType G) :
    isotropyFiltration e n = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun K ↦
    ⟨e.symm (OrbitType.mk K), (e.symm _).2, (e.apply_symm_apply _).symm⟩

/-- Monotonicity of `isotropyFiltration` in the stage index `k`. -/
theorem isotropyFiltration_mono {n : ℕ} (e : Fin n ≃ OrbitType G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    isotropyFiltration e k₁ ⊆ isotropyFiltration e k₂ :=
  fun _ ⟨i, hi, hK⟩ ↦ ⟨i, lt_of_lt_of_le hi hk, hK⟩

/-- Adjacent stages of `isotropyFiltration` differ by the single orbit type `e k`. -/
theorem isotropyFiltration_sdiff {n : ℕ} (e : Fin n ≃ OrbitType G) (k : Fin n) :
    isotropyFiltration e (k.1 + 1) \ isotropyFiltration e k.1 =
      {K : Subgroup G | OrbitType.mk K = e k} := by
  ext K; refine ⟨?_, fun hK ↦ ⟨⟨k, Nat.lt_succ_self _, hK⟩, fun ⟨i, _, hKi⟩ ↦ ?_⟩⟩
  · rintro ⟨⟨i, hi, hK⟩, hnot⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact False.elim (hnot ⟨i, hlt, hK⟩)
    · simpa [Fin.ext heq] using hK
  · have hik : i = k := e.injective (hKi.symm.trans hK); omega

/-- When `e` reflects the subconjugacy order (`e j ≤ e i → j ≤ i`), every stage
`isotropyFiltration e k` is either `∅` (for `k = 0`) or a
`PaperLib.ClassifyingSpace.IsSubgroupFamily`. -/
theorem isotropyFiltration_isFamilyOrEmpty {n : ℕ} (e : Fin n ≃ OrbitType G)
    (he : ∀ i j : Fin n, e j ≤ e i → j ≤ i) (k : ℕ) :
    isotropyFiltration e k = ∅ ∨
      PaperLib.ClassifyingSpace.IsSubgroupFamily (isotropyFiltration e k) := by
  by_cases hk : k = 0
  · subst hk; exact Or.inl (isotropyFiltration_zero e)
  · right; have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hbot : (⊥ : Subgroup G) ∈ isotropyFiltration e k := by
      have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ Fin.elim0 (hn0 ▸ e.symm ⊥)
      let i0 : Fin n := ⟨0, hn⟩; let j := e.symm (OrbitType.mk (⊥ : Subgroup G))
      have hj : j.1 = 0 := Nat.eq_zero_of_le_zero
        (he i0 j (by rw [e.apply_symm_apply, ← OrbitType.bot_def]; exact bot_le))
      exact ⟨j, hj ▸ hkpos, (e.apply_symm_apply _).symm⟩
    rw [PaperLib.ClassifyingSpace.isSubgroupFamily_iff]
    refine ⟨⟨⊥, hbot⟩, fun {K₁ K₂} ⟨i, hi, hKi⟩ hK₂ ↦ ?_, fun g {K} ⟨i, hi, hKi⟩ ↦ ?_⟩
    · let j := e.symm (OrbitType.mk K₂)
      have hj : e j ≤ e i := by
        rw [e.apply_symm_apply, ← hKi]
        exact OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hK₂⟩
      exact ⟨j, lt_of_le_of_lt (he i j hj) hi, (e.apply_symm_apply _).symm⟩
    · exact ⟨i, hi, by rw [subgroup_map_conj_eq_smul, OrbitType.mk_conj_smul, hKi]⟩

end Filtration

end IsotropyFiltration

/-! ### 2. Adjacent-Step Triangle, tom Dieck Splitting, and Top Single-Orbit Slice -/

namespace EquivariantFixedCategory
section TomDieckSplitting
variable {G : Type u} [Group G] [Finite G] (E : EquivariantFixedCategory.{v, u, w} G)

private lemma eFamTransition_eq_comp {ℱ₁ ℱ₂ : Set (Subgroup G)} (hℱ : ℱ₁ ⊆ ℱ₂) (X : E.Cat ⊤) :
    have : IsIso ((E.eFamIncl ℱ₂).app ((E.eFam ℱ₁).obj X)) :=
      ((E.isotropyLocalization ℱ₂).prop_iff_isIso_ε _).mp
        (E.famTorsion_mono hℱ (E.isZero_eTildeFam_eFam ℱ₁ X))
    E.eFamTransition hℱ X = inv ((E.eFamIncl ℱ₂).app ((E.eFam ℱ₁).obj X)) ≫
      (E.eFam ℱ₂).map ((E.eFamIncl ℱ₁).app X) := by
  have : IsIso ((E.eFamIncl ℱ₂).app ((E.eFam ℱ₁).obj X)) :=
    ((E.isotropyLocalization ℱ₂).prop_iff_isIso_ε _).mp
      (E.famTorsion_mono hℱ (E.isZero_eTildeFam_eFam ℱ₁ X))
  apply ((E.isotropyLocalization ℱ₂).bijective_postcomp_ε X
    (E.famTorsion_mono hℱ (E.isZero_eTildeFam_eFam ℱ₁ X))).1
  change E.eFamTransition hℱ X ≫ (E.eFamIncl ℱ₂).app X = (inv ((E.eFamIncl ℱ₂).app _) ≫
    (E.eFam ℱ₂).map ((E.eFamIncl ℱ₁).app X)) ≫ (E.eFamIncl ℱ₂).app X
  rw [E.eFamTransition_comp_eFamIncl, Category.assoc]
  erw [(E.eFamIncl ℱ₂).naturality ((E.eFamIncl ℱ₁).app X), Functor.id_map, IsIso.inv_hom_id_assoc]

/-- For adjacent isotropy families `ℱ₁ ⊆ ℱ₂` differing by a single orbit type `o`, categorical
`G`-fixed points fit into a distinguished triangle
`F^⊤(Eℱ₁,+ ∧ X) ⟶ F^⊤(Eℱ₂,+ ∧ X) ⟶ F^⊤(singleOrbitSlice o.out X) ⟶ F^⊤(Eℱ₁,+ ∧ X)[1]`
in `E.Cat ⊥`. -/
theorem adjacentOrbitStep_distTriang {ℱ₁ ℱ₂ : Set (Subgroup G)} {o : OrbitType G}
    (hsub : ℱ₁ ⊆ ℱ₂) (hsdiff : ℱ₂ \ ℱ₁ = {K : Subgroup G | OrbitType.mk K = o})
    (hℱ₁ : ℱ₁ = ∅ ∨ PaperLib.ClassifyingSpace.IsSubgroupFamily ℱ₁)
    (hℱ₂ : ℱ₂ = ∅ ∨ PaperLib.ClassifyingSpace.IsSubgroupFamily ℱ₂) (X : E.Cat ⊤) :
    ∃ δ : (E.catFixed ⊤).obj ((E.singleOrbitSlice o.out).obj X) ⟶
        ((E.catFixed ⊤).obj ((E.eFam ℱ₁).obj X))⟦(1 : ℤ)⟧,
      Triangle.mk ((E.catFixed ⊤).map (E.eFamTransition hsub X))
        ((E.catFixed ⊤).map ((E.eFam ℱ₂).map ((E.eTildeProj ℱ₁).app X)) ≫
          (E.catFixed ⊤).map ((E.adjacentOrbitIso hsub hsdiff hℱ₁ hℱ₂).hom.app X))
        δ ∈ distTriang (E.Cat ⊥) := by
  have hiso : IsIso ((E.eFamIncl ℱ₂).app ((E.eFam ℱ₁).obj X)) :=
    ((E.isotropyLocalization ℱ₂).prop_iff_isIso_ε _).mp
      (E.famTorsion_mono hsub (E.isZero_eTildeFam_eFam ℱ₁ X))
  let e₁ := (@asIso _ _ _ _ ((E.eFamIncl ℱ₂).app ((E.eFam ℱ₁).obj X)) hiso).symm
  let e₃ := (E.adjacentOrbitIso hsub hsdiff hℱ₁ hℱ₂).app X
  have hT_top := (E.eFam ℱ₂).map_distinguished _ (E.isotropy_distinguished ℱ₁ X)
  let δ₀ := e₃.inv ≫ ((E.eFam ℱ₂).mapTriangle.obj (Triangle.mk ((E.eFamIncl ℱ₁).app X)
    ((E.eTildeProj ℱ₁).app X) ((E.isotropyDelta ℱ₁).app X))).mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧'
  have hT_bot := (E.catFixed ⊤).map_distinguished _ (isomorphic_distinguished _ hT_top _
    (Triangle.isoMk _ _ e₁ (Iso.refl _) e₃.symm
      (by rw [Iso.refl_hom, Category.comp_id]; exact E.eFamTransition_eq_comp hsub X)
      (by dsimp [Triangle.mk]; rw [Category.assoc]; erw [e₃.hom_inv_id, Category.comp_id]; simp)
      (by dsimp [Triangle.mk, δ₀]; rw [Category.assoc, Category.assoc,
            ← (shiftFunctor (E.Cat ⊤) (1 : ℤ)).map_comp, e₁.inv_hom_id]
          erw [(shiftFunctor (E.Cat ⊤) (1 : ℤ)).map_id, Category.comp_id])) :
    Triangle.mk (E.eFamTransition hsub X)
      ((E.eFam ℱ₂).map ((E.eTildeProj ℱ₁).app X) ≫ e₃.hom) δ₀ ∈ distTriang (E.Cat ⊤))
  dsimp only [Functor.mapTriangle_obj, Triangle.mk] at hT_bot
  rw [Functor.map_comp] at hT_bot; exact ⟨_, hT_bot⟩

private noncomputable def biproductSplitUnitIso {α : Type*} [Fintype α] {C : Type*} [Category* C]
    [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C] (f : α → C) (Y : C) :
    (⨁ (fun s : α ⊕ Unit ↦ Sum.elim f (fun _ ↦ Y) s)) ≅ (⨁ f) ⊞ Y := by
  let g : α ⊕ Unit → C := Sum.elim f (fun _ ↦ Y)
  let B : BinaryBicone (⨁ f) Y :=
    { pt := ⨁ g, fst := biproduct.lift (fun a ↦ biproduct.π g (Sum.inl a))
      snd := biproduct.π g (Sum.inr ()), inl := biproduct.desc (fun a ↦ biproduct.ι g (Sum.inl a))
      inr := biproduct.ι g (Sum.inr ())
      inl_fst := by
        apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro a'
        erw [← Category.assoc, biproduct.ι_desc, Category.assoc, biproduct.lift_π, Category.comp_id]
        by_cases h : a = a'
        · subst h; erw [biproduct.ι_π_self, biproduct.ι_π_self]; rfl
        · erw [biproduct.ι_π_ne g (by simp [h]), biproduct.ι_π_ne f h]; rfl
      inl_snd := biproduct.hom_ext' _ _ fun a ↦ by
        erw [← Category.assoc, biproduct.ι_desc,
          Limits.comp_zero]; exact biproduct.ι_π_ne g (by simp)
      inr_fst := biproduct.hom_ext _ _ fun a ↦ by
        erw [Category.assoc, biproduct.lift_π, Limits.zero_comp]; exact biproduct.ι_π_ne g (by simp)
      inr_snd := biproduct.ι_π_self g (Sum.inr ()) }
  have htot : B.fst ≫ B.inl + B.snd ≫ B.inr = 𝟙 B.pt := by
    change biproduct.lift (fun a ↦ biproduct.π g (Sum.inl a)) ≫
        biproduct.desc (fun a ↦ biproduct.ι g (Sum.inl a)) +
      biproduct.π g (Sum.inr ()) ≫ biproduct.ι g (Sum.inr ()) = 𝟙 (⨁ g)
    rw [biproduct.lift_desc]; apply biproduct.hom_ext'; intro s
    rw [Preadditive.comp_add, Preadditive.comp_sum, Category.comp_id]
    rcases s with a₀ | ⟨⟩
    · have hsum : (∑ a : α, biproduct.ι g (Sum.inl a₀) ≫ biproduct.π g (Sum.inl a) ≫
          biproduct.ι g (Sum.inl a)) = biproduct.ι g (Sum.inl a₀) := by
        rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by
            rw [← Category.assoc, biproduct.ι_π_ne g (by simp [ha.symm]), Limits.zero_comp])
          (fun h ↦ absurd (Finset.mem_univ a₀) h), ← Category.assoc, biproduct.ι_π_self,
          Category.id_comp]
      rw [hsum, ← Category.assoc, biproduct.ι_π_ne g (by simp), Limits.zero_comp, add_zero]
    · have hsum : (∑ a : α, biproduct.ι g (Sum.inr ()) ≫ biproduct.π g (Sum.inl a) ≫
          biproduct.ι g (Sum.inl a)) = 0 := Finset.sum_eq_zero fun a _ ↦ by
        rw [← Category.assoc, biproduct.ι_π_ne g (by simp), Limits.zero_comp]
      rw [hsum, zero_add, ← Category.assoc, biproduct.ι_π_self, Category.id_comp]
  exact biprod.uniqueUpToIso (⨁ f) Y (isBinaryBilimitOfTotal B htot)

/-- **tom Dieck orbit-type splitting theorem**: for every finite `G`-set `Y`, categorical
`G`-fixed points of the equivariant suspension spectrum `Σ^∞_+ Y` split across `OrbitType G`
into single-orbit slices:
`F^⊤(Σ^∞_+ Y) ≅ ⨁_{o : OrbitType G} F^⊤(singleOrbitSlice o.out (Σ^∞_+ Y))`. -/
theorem categoricalFixed_tomDieck_orbitSplitting (Y : Type u) [MulAction G Y] [Finite Y] :
    Nonempty ((E.catFixed ⊤).obj (E.suspSpectrum Y) ≅
      ⨁ (fun o : OrbitType G ↦
        (E.catFixed ⊤).obj ((E.singleOrbitSlice o.out).obj (E.suspSpectrum Y)))) := by
  classical
  have : HasBinaryBiproducts (E.Cat ⊥) := hasBinaryBiproducts_of_finite_biproducts (E.Cat ⊥)
  obtain ⟨e, he⟩ := exists_orbitType_linearExtension G; let n := Fintype.card (OrbitType G)
  let S : OrbitType G → E.Cat ⊥ :=
    fun o ↦ (E.catFixed ⊤).obj ((E.singleOrbitSlice o.out).obj (E.suspSpectrum Y))
  have hstep : ∀ (k : ℕ) (_hk : k ≤ n),
      Nonempty ((E.catFixed ⊤).obj ((E.eFam (isotropyFiltration e k)).obj (E.suspSpectrum Y)) ≅
        ⨁ (fun i : {i : Fin n // i.1 < k} ↦ S (e i.1))) := by
    intro k; induction k with
    | zero =>
      intro _; have hz1 : IsZero ((E.catFixed ⊤).obj ((E.eFam (isotropyFiltration e 0)).obj
          (E.suspSpectrum Y))) := by
        rw [isotropyFiltration_zero]; exact (E.catFixed ⊤).map_isZero (E.isZero_eFam_empty _)
      exact ⟨hz1.iso ((IsZero.iff_id_eq_zero _).mpr <|
        biproduct.hom_ext _ _ fun i ↦ absurd i.2 (Nat.not_lt_zero _))⟩
    | succ k ih =>
      intro hk; have hk_lt : k < n := hk; obtain ⟨ih_iso⟩ := ih (Nat.le_of_lt hk_lt)
      let kFin : Fin n := ⟨k, hk_lt⟩; let hsub := isotropyFiltration_mono e (Nat.le_succ k)
      have hsdiff := isotropyFiltration_sdiff e kFin
      have hF₁ := isotropyFiltration_isFamilyOrEmpty e he k
      have hF₂ := isotropyFiltration_isFamilyOrEmpty e he (k + 1)
      obtain ⟨δ, hT⟩ := E.adjacentOrbitStep_distTriang hsub hsdiff hF₁ hF₂ (E.suspSpectrum Y)
      let fTrans := (E.catFixed ⊤).map (E.eFamTransition hsub (E.suspSpectrum Y))
      have hsplit : IsSplitMono fTrans := E.suspSpectrum_orbitStep_split Y hsub hsdiff hF₁ hF₂
        (E.eFamTransition hsub (E.suspSpectrum Y)) (E.eFamTransition_comp_eFamIncl hsub _)
      have hδ0 : δ = 0 := by
        have hcomp0 : δ ≫ fTrans⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
        calc δ = δ ≫ (𝟙 _)⟦(1 : ℤ)⟧' := by simp
          _ = δ ≫ (fTrans ≫ retraction fTrans)⟦(1 : ℤ)⟧' := by rw [hsplit.id]
          _ = (δ ≫ fTrans⟦(1 : ℤ)⟧') ≫ (retraction fTrans)⟦(1 : ℤ)⟧' := by
              rw [Functor.map_comp, Category.assoc]
          _ = 0 := by rw [hcomp0, zero_comp]
      obtain ⟨ebip, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hδ0
      let eqv : {i : Fin n // i.1 < k} ⊕ Unit ≃ {i : Fin n // i.1 < k + 1} :=
        { toFun := fun s ↦ match s with
            | Sum.inl ⟨i, hi⟩ => ⟨i, Nat.lt_succ_of_lt hi⟩
            | Sum.inr _ => ⟨kFin, Nat.lt_succ_self k⟩
          invFun := fun ⟨i, _⟩ ↦ if hlt : i.1 < k then Sum.inl ⟨i, hlt⟩ else Sum.inr ()
          left_inv := fun s ↦ by
            rcases s with ⟨i, hi⟩ | ⟨⟩
            · simp [hi]
            · simp [kFin]
          right_inv := fun ⟨i, hi⟩ ↦ by
            by_cases hlt : i.1 < k
            · simp only [hlt, ↓reduceDIte]
            · have heq : i.1 = k := by omega
              simp only [hlt, ↓reduceDIte]; ext; exact heq.symm }
      let fSub : {i : Fin n // i.1 < k} → E.Cat ⊥ := fun i ↦ S (e i.1)
      let eBip : (⨁ fSub) ⊞ S (e kFin) ≅ ⨁ (fun i : {i : Fin n // i.1 < k + 1} ↦ S (e i.1)) :=
        (biproductSplitUnitIso fSub (S (e kFin))).symm ≪≫ biproduct.whiskerEquiv eqv
          (f := fun s ↦ Sum.elim fSub (fun _ ↦ S (e kFin)) s) (g := fun i ↦ S (e i.1))
          (fun s ↦ by rcases s with ⟨_, _⟩ | ⟨⟩ <;> exact Iso.refl _)
      exact ⟨ebip ≪≫ biprod.mapIso ih_iso (Iso.refl _) ≪≫ eBip⟩
  obtain ⟨eN⟩ := hstep n le_rfl
  have hisoUniv : IsIso ((E.eFamIncl Set.univ).app (E.suspSpectrum Y)) :=
    ((E.isotropyLocalization Set.univ).prop_iff_isIso_ε _).mp (E.isZero_eTildeFam_univ _)
  have eTop : (E.catFixed ⊤).obj (E.suspSpectrum Y) ≅
      (E.catFixed ⊤).obj ((E.eFam (isotropyFiltration e n)).obj (E.suspSpectrum Y)) := by
    rw [isotropyFiltration_top]
    exact ((E.catFixed ⊤).mapIso (@asIso _ _ _ _ ((E.eFamIncl Set.univ).app _) hisoUniv)).symm
  let eqvTop : {i : Fin n // i.1 < n} ≃ OrbitType G :=
    ⟨fun i ↦ e i.1, fun o ↦ ⟨e.symm o, (e.symm o).2⟩, fun ⟨_, _⟩ ↦ by simp, fun _ ↦ by simp⟩
  exact ⟨eTop ≪≫ eN ≪≫ biproduct.whiskerEquiv eqvTop (fun _ ↦ Iso.refl _)⟩

/-- Canonical isomorphism identifying categorical `G`-fixed points of the top single-orbit slice
`singleOrbitSlice ⊤ X` with geometric `G`-fixed points `Φ^⊤(X)`. -/
noncomputable def categoricalFixedSingleOrbitSliceTopIso (X : E.Cat ⊤) :
    (E.catFixed ⊤).obj ((E.singleOrbitSlice ⊤).obj X) ≅ (E.geomFixed ⊤).obj X :=
  have hisoUniv : IsIso ((E.eFamIncl (closureBelowFamily (⊤ : Subgroup G))).app
      ((E.eTildeFam (properSubconjugateFamily G ⊤)).obj X)) := by
    rw [closureBelowFamily_top]
    exact ((E.isotropyLocalization Set.univ).prop_iff_isIso_ε _).mp (E.isZero_eTildeFam_univ _)
  (E.catFixed ⊤).mapIso (@asIso _ _ _ _ ((E.eFamIncl _).app _) hisoUniv) ≪≫
    ((E.geomFixedIso ⊤).app X).symm

/-- For every `X : E.Cat ⊤`, categorical `G`-fixed points of the top single-orbit slice
`singleOrbitSlice ⊤ X` are isomorphic to geometric `G`-fixed points `Φ^⊤(X)`. -/
theorem categoricalFixed_singleOrbitSlice_top (X : E.Cat ⊤) :
    Nonempty ((E.catFixed ⊤).obj ((E.singleOrbitSlice ⊤).obj X) ≅ (E.geomFixed ⊤).obj X) :=
  ⟨E.categoricalFixedSingleOrbitSliceTopIso X⟩

end TomDieckSplitting

end EquivariantFixedCategory

end PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck
